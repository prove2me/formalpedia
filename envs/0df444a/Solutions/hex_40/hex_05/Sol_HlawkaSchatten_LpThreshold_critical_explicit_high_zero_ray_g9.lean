-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:00:42.217255+00:00
-- url     : https://prove2.me/submissions/2154b4d4-b5c7-4457-a21e-fa6fee6be653

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_ratio_pow {z : ℝ} {m n : ℕ} (hz : 0 ≤ z) (hn : n ≠ 0) :
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n = z ^ m := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n =
        (z ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = z ^ (m : ℝ) := by rw [← Real.rpow_mul hz, div_mul_cancel₀ _ hcast]
    _ = z ^ m := Real.rpow_natCast z m

theorem rpow_ratio_le_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    z ^ ((m : ℝ) / (n : ℝ)) ≤ bound ↔ z ^ m ≤ bound ^ n := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hz _) hb hn, rpow_ratio_pow hz hn]

theorem le_rpow_ratio_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    bound ≤ z ^ ((m : ℝ) / (n : ℝ)) ↔ bound ^ n ≤ z ^ m := by
  rw [← pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hz _) hn, rpow_ratio_pow hz hn]

theorem moment_omitted_residual_nonpos_of_rational_powers {q cap budget : ℝ}
    (x beta lo hi lower upper : Fin 3 → ℝ)
    (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, hi j ≤ 1)
    (hLower : ∀ j, lo j ≤ |x j|) (hUpper : ∀ j, |x j| ≤ hi j)
    (hLowerPower : ∀ j, 0 ≤ lower j ∧ lower j ^ 5 ≤ lo j ^ 8)
    (hUpperPower : ∀ j, 0 ≤ upper j ∧ hi j ^ 19 ≤ upper j ^ 12)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))
    (hbudgetLower : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw hq₀).trans
    rcases hcap with ⟨hcap₁, hproof⟩ | ⟨hcap₁, hproof⟩
    · have hratio : cap ^ (19 / 12 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hcap₁ (by norm_num) hq).trans hratio
    · have hratio : cap ^ (8 / 5 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=8) (n:=5) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_le hcap₁ hq').trans hratio
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      have hratio : lower j ≤ lo j ^ (8 / 5 : ℝ) := by
        exact (le_rpow_ratio_iff (m:=8) (n:=5) (hlo j) (hLowerPower j).1 (by decide)).mpr
          (hLowerPower j).2
      have hbase := Real.rpow_le_rpow (hlo j) (hLower j) (by norm_num : 0 ≤ (8 / 5 : ℝ))
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) hq₀ hq'
      exact hratio.trans (hbase.trans hexponent)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      have hratio : hi j ^ (19 / 12 : ℝ) ≤ upper j := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) ((abs_nonneg _).trans (hUpper j))
          (hUpperPower j).1 (by decide)).mpr (hUpperPower j).2
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) (by norm_num) hq
      have hbase := Real.rpow_le_rpow (abs_nonneg (x j)) (hUpper j)
        (by norm_num : 0 ≤ (19 / 12 : ℝ))
      exact hexponent.trans (hbase.trans hratio)
  exact sub_nonpos.mpr (hmoment.trans (hbudgetLower.trans hsum))


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def pairedMomentResidual (q C t a b c : ℝ) : ℝ :=
  (1-C)*moment q c+moment q (a+b-c)-
    (1-C*t)*moment q a-(1-C*(1-t))*moment q b

theorem pairedMomentResidual_neg (q C t a b c : ℝ) :
    pairedMomentResidual q C t (-a) (-b) (-c)=pairedMomentResidual q C t a b c := by
  unfold pairedMomentResidual
  rw [show -a + -b - -c= -(a+b-c) by ring]
  simp only [moment,abs_neg]

/-- Two complementary interpolation points give one joint Jensen gap. -/
theorem pairedMomentResidual_le_jensen {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b) :
    pairedMomentResidual q C t a b c ≤
      C*(t-θ)*(moment q a-moment q b)-
        q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
  have H₀ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb hθ hθ₁
  have H₁ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb
    (sub_nonneg.mpr hθ₁) (sub_le_self 1 hθ)
  simp only [Real.one_rpow,mul_one,sub_sub_cancel] at H₀ H₁
  change q*(q-1)/2*θ*(1-θ)*(b-a)^2≤
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) at H₀
  rw [←hc] at H₀
  rw [show (1-θ)*a+θ*b=a+b-c by rw [hc]; ring] at H₁
  have H := add_le_add (mul_le_mul_of_nonneg_left H₀ (sub_nonneg.mpr hC)) H₁
  unfold pairedMomentResidual
  linarith only [H]

theorem pairedMomentResidual_nonpos_of_convex_wedge {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC₀ : 0≤C) (hC₁ : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b)
    (hw : (t≤θ ∧ |b|≤|a|) ∨ (θ≤t ∧ |a|≤|b|)) :
    pairedMomentResidual q C t a b c≤0 := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have gap : 0≤q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
    have hC₂ : 0≤2-C := by linarith only [hC₁]
    positivity
  have mismatch : C*(t-θ)*(moment q a-moment q b)≤0 := by
    rcases hw with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₀ (sub_nonpos.mpr ht))
        (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hm hq₀))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₀ (sub_nonneg.mpr ht))
        (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg a) hm hq₀))
  exact (pairedMomentResidual_le_jensen hq hq₂ hC₁ ha hb hθ hθ₁ hc).trans
    (sub_nonpos.mpr (mismatch.trans gap))

private theorem moment_abs_difference_le_sub {q a b : ℝ} (hq : 1<q)
    (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*|a-b| := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have bound (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : ‖q*signedMoment q z‖≤q := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq₀]
    refine mul_le_of_le_one_right hq₀ ?_
    unfold signedMoment
    split
    · rename_i h
      rw [abs_of_nonneg (Real.rpow_nonneg h _)]
      exact Real.rpow_le_one h hz.2 (sub_nonneg.mpr hq.le)
    · rename_i h
      have hneg : 0≤-z := neg_nonneg.mpr (le_of_not_ge h)
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hneg _)]
      exact Real.rpow_le_one hneg (neg_le.mp hz.1) (sub_nonneg.mpr hq.le)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_moment hq z).hasDerivWithinAt) bound (convex_Icc (-1:ℝ) 1)
    (abs_le.mp hb) (abs_le.mp ha)

theorem moment_abs_difference_le {q a b : ℝ} (hq : 1<q) (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*min |a-b| |a+b| := by
  rw [mul_min_of_nonneg _ _ (zero_lt_one.trans hq).le]
  refine le_min (moment_abs_difference_le_sub hq ha hb) ?_
  simpa only [moment,abs_neg,sub_neg_eq_add] using
    (moment_abs_difference_le_sub hq ha (show |-b|≤1 by simpa only [abs_neg] using hb))

private theorem capped_product_le {C Cmax q δ s m g : ℝ} (hC : 0≤C) (hCmax : C≤Cmax)
    (hq : 0≤q) (hm : 0≤m) (hm' : m≤q*δ) (hg : 0≤g) (hs : Cmax*s*δ≤g) :
    C*s*m≤q*g := by
  by_cases hsign : 0≤s
  · calc
      _ ≤ (Cmax*s)*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hsign) hm
      _ ≤ (Cmax*s)*(q*δ) :=
        mul_le_mul_of_nonneg_left hm' (mul_nonneg (hC.trans hCmax) hsign)
      _ = q*(Cmax*s*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hq
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hsign)) hm).trans (mul_nonneg hq hg)

/-- Certify the fixed center with rational data for the two possible signs of the mismatch. -/
theorem pairedMomentResidual_nonpos_of_order {q C Cmax t tLo tHi a b c κ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : 0≤C) (hCmax : C≤Cmax) (hC₁ : Cmax≤1)
    (ha : |a|≤1) (hb : |b|≤1) (hbc : b≤c) (hca : c≤a)
    (htLo : tLo≤t) (htHi : t≤tHi) (hκ : 0≤κ) (hκq : κ≤q-1)
    (hFirst : 0<a+b →
      Cmax*(tHi*(a-b)-(c-b))≤(2-Cmax)*κ/2*(c-b)*(a-c))
    (hSecond : a+b<0 →
      Cmax*((c-b)-tLo*(a-b))≤(2-Cmax)*κ/2*(c-b)*(a-c)) :
    pairedMomentResidual q C t a b c≤0 := by
  rcases (hbc.trans hca).eq_or_lt with hab | hab
  · have hc := le_antisymm hca (hab ▸ hbc)
    subst a
    subst c
    rw [pairedMomentResidual,add_sub_cancel_right]
    ring_nf <;> exact le_rfl
  let δ := a-b
  let θ := (c-b)/δ
  let g := (2-Cmax)*κ/2*(c-b)*(a-c)
  have hδ : 0<δ := sub_pos.mpr hab
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hbc) hδ.le
  have hθ₁ : θ≤1 := (div_le_one hδ).mpr (sub_le_sub_right hca b)
  have hθδ : θ*δ=c-b := div_mul_cancel₀ _ hδ.ne'
  have hc : c=θ*a+(1-θ)*b := by
    calc
      c = b+(c-b) := by ring
      _ = b+θ*δ := by rw [hθδ]
      _ = _ := by dsimp only [δ]; ring
  have hv : (1-θ)*δ=a-c := by
    calc
      _ = δ-θ*δ := by ring
      _ = _ := by rw [hθδ]; dsimp only [δ]; ring
  have hdist : θ*(1-θ)*(a-b)^2=(c-b)*(a-c) := by
    change θ*(1-θ)*δ^2=_
    rw [show θ*(1-θ)*δ^2=(θ*δ)*((1-θ)*δ) by ring,hθδ,hv]
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have hdelta : |moment q a-moment q b|≤q*δ := by
    simpa only [δ,abs_of_pos (sub_pos.mpr hab)] using moment_abs_difference_le_sub hq ha hb
  have hCmax₀ := hC.trans hCmax
  have hg : 0≤g := by
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hC₁]) hκ)
      (by norm_num)) (sub_nonneg.mpr hbc)) (sub_nonneg.mpr hca)
  have hmismatch : C*(t-θ)*(moment q a-moment q b)≤q*g := by
    rcases lt_trichotomy 0 (a+b) with hsign | hsign | hsign
    · have hmag : |b|≤|a| := abs_le.mpr
        ⟨(neg_le_neg (le_abs_self a)).trans (by linarith only [hsign]),
          hab.le.trans (le_abs_self a)⟩
      have hm : 0≤moment q a-moment q b :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hmag hq₀)
      have hs : Cmax*(t-θ)*δ≤g := by
        calc
          _ = Cmax*(t*δ-(c-b)) := by
            rw [mul_assoc,show (t-θ)*δ=t*δ-θ*δ by ring,hθδ]
          _ ≤ Cmax*(tHi*δ-(c-b)) := by gcongr
          _ ≤ _ := hFirst hsign
      exact capped_product_le hC hCmax hq₀ hm (by simpa only [abs_of_nonneg hm] using hdelta) hg hs
    · have hs : a= -b := by linarith only [hsign]
      have hm : moment q a=moment q b := by simp only [hs,moment,abs_neg]
      simpa only [hm,sub_self,mul_zero] using mul_nonneg hq₀ hg
    · have hmag : |a|≤|b| := abs_le.mpr
        ⟨(neg_abs_le b).trans hab.le,(show a≤ -b by linarith only [hsign]).trans (neg_le_abs b)⟩
      have hm : 0≤moment q b-moment q a :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hmag hq₀)
      have hm' : moment q b-moment q a≤q*δ := by
        have E : moment q a-moment q b= -(moment q b-moment q a) := by ring
        simpa only [E,abs_neg,abs_of_nonneg hm] using hdelta
      have hs : Cmax*(θ-t)*δ≤g := by
        calc
          _ = Cmax*((c-b)-t*δ) := by
            rw [mul_assoc,show (θ-t)*δ=θ*δ-t*δ by ring,hθδ]
          _ ≤ Cmax*((c-b)-tLo*δ) := by gcongr
          _ ≤ _ := hSecond hsign
      calc
        _ = C*(θ-t)*(moment q b-moment q a) := by ring
        _ ≤ _ := capped_product_le hC hCmax hq₀ hm hm' hg hs
  have hbudget : q*g≤q*(q-1)*(2-C)/2*((c-b)*(a-c)) := by
    dsimp only [g]
    have hscale : (2-Cmax)*κ≤(2-C)*(q-1) :=
      mul_le_mul (by linarith only [hCmax]) hκq hκ (by linarith only [hCmax,hC₁])
    have hprod := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca)
    calc
      _ = q*((2-Cmax)*κ/2*((c-b)*(a-c))) := by ring
      _ ≤ q*((2-C)*(q-1)/2*((c-b)*(a-c))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hscale (by norm_num)) hprod) hq₀
      _ = _ := by ring
  have H := pairedMomentResidual_le_jensen (t:=t) hq hq₂ (hCmax.trans hC₁) ha hb hθ hθ₁ hc
  rw [hdist] at H
  exact H.trans (sub_nonpos.mpr (hmismatch.trans hbudget))

def pairedQuadratic (α β γ η ζ a b c : ℝ) : ℝ :=
  α*(c-b)*(a-c)+β*a+γ*b+η*c+ζ

private theorem concaveOn_pairedQuadratic_left (α β γ η ζ b c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun a => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_right (α β γ η ζ a c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun b => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_middle (α β γ η ζ a b l h : ℝ) (hα : 0≤α) :
    ConcaveOn ℝ (Icc l h) (fun c => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  calc
    _ ≤ s*pairedQuadratic α β γ η ζ a b x+t*pairedQuadratic α β γ η ζ a b y+
          α*s*t*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [pairedQuadratic]
      rw [show t=1-s by linarith only [hst]]
      ring

private theorem nonneg_of_interval_endpoints {f : ℝ → ℝ} {l h x : ℝ}
    (hc : ConcaveOn ℝ (Icc l h) f) (hx : x∈Icc l h) (hl : 0≤f l) (hh : 0≤f h) :
    0≤f x := by
  have hlo : l≤h := hx.1.trans hx.2
  exact (le_min hl hh).trans (hc.min_le_of_mem_Icc ⟨le_rfl,hlo⟩ ⟨hlo,le_rfl⟩ hx)

/-- A singleton interval fixes one ray coordinate, leaving four rectangle corners. -/
theorem pairedQuadratic_nonneg_of_corners {α β γ η ζ a b c aLo aHi bLo bHi cLo cHi : ℝ}
    (hα : 0≤α) (ha : a∈Icc aLo aHi) (hb : b∈Icc bLo bHi) (hc : c∈Icc cLo cHi)
    (corners : ∀ x y z : ℝ, (x=aLo ∨ x=aHi) → (y=bLo ∨ y=bHi) → (z=cLo ∨ z=cHi) →
      0≤pairedQuadratic α β γ η ζ x y z) :
    0≤pairedQuadratic α β γ η ζ a b c := by
  have alongC (x y : ℝ) (hx : x=aLo ∨ x=aHi) (hy : y=bLo ∨ y=bHi) :
      0≤pairedQuadratic α β γ η ζ x y c :=
    nonneg_of_interval_endpoints (f:=fun z => pairedQuadratic α β γ η ζ x y z)
      (concaveOn_pairedQuadratic_middle α β γ η ζ x y cLo cHi hα) hc
      (corners x y cLo hx hy (Or.inl rfl)) (corners x y cHi hx hy (Or.inr rfl))
  have alongB (x : ℝ) (hx : x=aLo ∨ x=aHi) :
      0≤pairedQuadratic α β γ η ζ x b c :=
    nonneg_of_interval_endpoints (f:=fun y => pairedQuadratic α β γ η ζ x y c)
      (concaveOn_pairedQuadratic_right α β γ η ζ x c bLo bHi) hb
      (alongC x bLo hx (Or.inl rfl)) (alongC x bHi hx (Or.inr rfl))
  exact nonneg_of_interval_endpoints (f:=fun x => pairedQuadratic α β γ η ζ x b c)
    (concaveOn_pairedQuadratic_left α β γ η ζ b c aLo aHi) ha
    (alongB aLo (Or.inl rfl)) (alongB aHi (Or.inr rfl))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def pairedRayCoordinates (omitted : Fin 3) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![z 1, -z 2, -z 0], ![z 0, -z 2, -z 1], ![z 0, z 1, z 2]] omitted

def pairedRayIndex (omitted : Fin 3) : Fin 3 → Fin 3 :=
  ![![1, 2, 0], ![0, 2, 1], ![0, 1, 2]] omitted

theorem pairedRay_magnitude (omitted j : Fin 3) (z : Fin 3 → ℝ) :
    |pairedRayCoordinates omitted z j| = |z (pairedRayIndex omitted j)| := by
  fin_cases omitted <;> fin_cases j <;>
    simp [pairedRayCoordinates, pairedRayIndex, Matrix.cons_val_two]

theorem omitted_residual_eq_paired {q C t : ℝ} (z beta : Fin 3 → ℝ) (omitted : Fin 3)
    (hsum : (∑ j, beta j) = 1)
    (hC : C = 1 + beta (pairedRayIndex omitted 2))
    (ht : C * t = 1 - beta (pairedRayIndex omitted 0)) :
    moment q (z 2 - z 0 - z 1) - (∑ j, beta j * moment q (z j)) =
      let w := pairedRayCoordinates omitted z
      pairedMomentResidual q C t (w 0) (w 1) (w 2) := by
  let w := pairedRayCoordinates omitted z
  let b := fun j => beta (pairedRayIndex omitted j)
  change _ = pairedMomentResidual q C t (w 0) (w 1) (w 2)
  have hsum' : b 0 + b 1 + b 2 = 1 := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;>
      linarith only [hsum]
  have hraw : w 0 + w 1 - w 2 = -(z 2 - z 0 - z 1) := by
    fin_cases omitted <;> simp [w, pairedRayCoordinates, Matrix.cons_val_two] <;> ring
  have hm (j : Fin 3) : moment q (w j) = moment q (z (pairedRayIndex omitted j)) := by
    unfold moment
    rw [pairedRay_magnitude]
  have hsumMoment :
      b 0 * moment q (w 0) + b 1 * moment q (w 1) + b 2 * moment q (w 2) =
        ∑ j, beta j * moment q (z j) := by
    rw [hm, hm, hm, Fin.sum_univ_three]
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;> ring
  have hFirst : 1 - C * t = b 0 := by linarith only [ht]
  have hSecond : 1 - C * (1 - t) = b 1 := by
    rw [mul_sub, mul_one]
    linarith only [hC, ht, hsum']
  have hThird : 1 - C = - b 2 := by linarith only [hC]
  unfold pairedMomentResidual
  rw [hraw, moment_even, hFirst, hSecond, hThird, ← hsumMoment]
  ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

private def rationalRayPowerBounds (r : RayRectangle) (main : Fin 3)
    (lower upper : Fin 3 → ℚ) : Prop :=
  let ranges := monotoneRayBounds r main
  ∀ j, maximumMagnitude (ranges j) ≤ 1 ∧
    (0 ≤ lower j ∧ lower j ^ 5 ≤ minimumMagnitude (ranges j) ^ 8) ∧
    (0 ≤ upper j ∧ maximumMagnitude (ranges j) ^ 19 ≤ upper j ^ 12)

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) :
    Decidable (rationalRayPowerBounds r main lower upper) := by
  unfold rationalRayPowerBounds
  infer_instance

private def rationalRayBudget (p : RayProfile) (lower upper : Fin 3 → ℚ) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * lower j else p.omittedBeta j * upper j

private def rationalOmittedValid (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ)
    (p : RayProfile) : Prop :=
  let cap := maximumMagnitude (omittedRayBounds (monotoneRayBounds r main))
  let budget := rationalRayBudget p lower upper
  0 ≤ budget ∧ ((cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) (p : RayProfile) :
    Decidable (rationalOmittedValid r main lower upper p) := by
  unfold rationalOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_rational_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {lower upper : Fin 3 → ℚ} (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (powers : rationalRayPowerBounds r main lower upper)
    (valid : rationalOmittedValid r main lower upper p)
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
  have hbudget : (rationalRayBudget p lower upper : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then (p.omittedBeta j : ℝ) * (lower j : ℝ)
        else (p.omittedBeta j : ℝ) * (upper j : ℝ) := by
    unfold rationalRayBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_rational_powers z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    (fun j => lower j) (fun j => upper j) hq hq'
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => by exact_mod_cast (powers j).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (fun j => by exact_mod_cast (powers j).2.1)
    (fun j => by exact_mod_cast (powers j).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.1)
    (by exact_mod_cast valid.2) hbudget.le

theorem adaptiveCornerCheck_omitted_rational {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

private def reflectRayInterval (r : RatInterval) : RatInterval := ⟨-r.hi, -r.lo⟩

private theorem reflectRayInterval_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    (reflectRayInterval r).Contains (-x) := by
  unfold reflectRayInterval RatInterval.Contains
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private def pairedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3) : Fin 3 → RatInterval :=
  ![![r 1, reflectRayInterval (r 2), reflectRayInterval (r 0)],
    ![r 0, reflectRayInterval (r 2), reflectRayInterval (r 1)], ![r 0, r 1, r 2]] omitted

private theorem pairedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted j : Fin 3) :
    (pairedRayBox r omitted j).Contains (pairedRayCoordinates omitted z j) := by
  fin_cases omitted <;> fin_cases j <;>
    first | exact h _ | exact reflectRayInterval_contains (h _)

private def orientedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : RatInterval :=
  if reverse then reflectRayInterval (pairedRayBox r omitted j) else pairedRayBox r omitted j

private def orientedRayCoordinates (z : Fin 3 → ℝ) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : ℝ :=
  if reverse then -(pairedRayCoordinates omitted z j) else pairedRayCoordinates omitted z j

private theorem orientedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted : Fin 3) (reverse : Bool) (j : Fin 3) :
    (orientedRayBox r omitted reverse j).Contains (orientedRayCoordinates z omitted reverse j) := by
  cases reverse
  · exact pairedRayBox_contains h omitted j
  · exact reflectRayInterval_contains (pairedRayBox_contains h omitted j)

private def rayIntervalEndpoint (r : RatInterval) (i : Fin 2) : ℚ := ![r.lo, r.hi] i

private def rationalPairedCorners (r : Fin 3 → RatInterval) (α β γ η : ℚ) : Prop :=
  ∀ i j k : Fin 2, let a := rayIntervalEndpoint (r 0) i
                  let b := rayIntervalEndpoint (r 1) j
                  let c := rayIntervalEndpoint (r 2) k
                  0 ≤ α * (c-b) * (a-c) + β*a + γ*b + η*c

private instance (r : Fin 3 → RatInterval) (α β γ η : ℚ) :
    Decidable (rationalPairedCorners r α β γ η) := by
  unfold rationalPairedCorners
  infer_instance

private theorem rationalPairedCorners_nonneg {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    {α β γ η : ℚ} (hα : 0 ≤ α) (contains : ∀ j, (r j).Contains (z j))
    (proof : rationalPairedCorners r α β γ η) :
    0 ≤ pairedQuadratic (α : ℝ) (β : ℝ) (γ : ℝ) (η : ℝ) 0 (z 0) (z 1) (z 2) := by
  refine pairedQuadratic_nonneg_of_corners (by exact_mod_cast hα) (contains 0) (contains 1) (contains 2) ?_
  intro a b c ha hb hc
  rcases ha with h | h <;> rcases hb with i | i <;> rcases hc with j | j <;>
    rw [h, i, j] <;> simp only [pairedQuadratic, add_zero]
  all_goals first
    | exact_mod_cast proof 0 0 0
    | exact_mod_cast proof 0 0 1
    | exact_mod_cast proof 0 1 0
    | exact_mod_cast proof 0 1 1
    | exact_mod_cast proof 1 0 0
    | exact_mod_cast proof 1 0 1
    | exact_mod_cast proof 1 1 0
    | exact_mod_cast proof 1 1 1

private def pairedTransfer (p : RayProfile) (omitted : Fin 3) : ℚ :=
  1 + p.omittedBeta (pairedRayIndex omitted 2)

private def pairedBlend (p : RayProfile) (omitted : Fin 3) : ℚ :=
  (1 - p.omittedBeta (pairedRayIndex omitted 0)) / pairedTransfer p omitted

private def quadraticOmittedValid (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Prop :=
  let box := orientedRayBox (monotoneRayBounds r main) omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  let α := (2-C)*(29/100)
  0 < C ∧ C ≤ 1 ∧ (∑ j, p.omittedBeta j)=1 ∧
    (∀ j, maximumMagnitude (box j) ≤ 1) ∧
    (box 1).hi ≤ (box 2).lo ∧ (box 2).hi ≤ (box 0).lo ∧
    (0 < (box 0).hi + (box 1).hi → rationalPairedCorners box α (-C*t) (C*(t-1)) C) ∧
    ((box 0).lo + (box 1).lo < 0 → rationalPairedCorners box α (C*t) (C*(1-t)) (-C))

private instance (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Decidable (quadraticOmittedValid r main p omitted reverse) := by
  unfold quadraticOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_quadratic_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {omitted : Fin 3} {reverse : Bool} (hq : 1 < q) (hq' : q ≤ 2)
    (hκ : 29 / 50 ≤ q-1) (valid : quadraticOmittedValid r main p omitted reverse)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  let box := orientedRayBox ranges omitted reverse
  let u := orientedRayCoordinates z omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  change moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have orig (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have contained (j : Fin 3) : (box j).Contains (u j) := orientedRayBox_contains orig omitted reverse j
  have hC : 0 < C := valid.1
  have hC₁ : C ≤ 1 := valid.2.1
  have hα : 0 ≤ (2-C)*(29/100) := by
    have hn : 0 ≤ 2-C := by linarith only [hC₁]
    positivity
  have hunit (j : Fin 3) : |u j| ≤ 1 :=
    (magnitude_contains (contained j)).2.2.trans (by exact_mod_cast valid.2.2.2.1 j)
  have hb : u 1 ≤ u 2 := (contained 1).2.trans
    ((show ((box 1).hi:ℝ) ≤ (box 2).lo by exact_mod_cast valid.2.2.2.2.1).trans (contained 2).1)
  have hc : u 2 ≤ u 0 := (contained 2).2.trans
    ((show ((box 2).hi:ℝ) ≤ (box 0).lo by exact_mod_cast valid.2.2.2.2.2.1).trans (contained 0).1)
  have first (h : 0 < u 0+u 1) :
      (C:ℝ)*((t:ℝ)*(u 0-u 1)-(u 2-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have upper : 0 < (box 0).hi+(box 1).hi := by
      exact_mod_cast (show (0:ℝ) < ((box 0).hi:ℝ)+(box 1).hi by
        linarith only [h,(contained 0).2,(contained 1).2])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.1 upper)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have second (h : u 0+u 1 < 0) :
      (C:ℝ)*((u 2-u 1)-(t:ℝ)*(u 0-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have lower : (box 0).lo+(box 1).lo < 0 := by
      exact_mod_cast (show ((box 0).lo:ℝ)+(box 1).lo < (0:ℝ) by
        linarith only [h,(contained 0).1,(contained 1).1])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.2 lower)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have done := pairedMomentResidual_nonpos_of_order hq hq'
    (show (0:ℝ) ≤ C by exact_mod_cast hC.le) (le_refl (C:ℝ))
    (show (C:ℝ) ≤ 1 by exact_mod_cast hC₁) (hunit 0) (hunit 1) hb hc
    (le_refl (t:ℝ)) (le_refl (t:ℝ)) (by norm_num) hκ first second
  have ht : C*t = 1-p.omittedBeta (pairedRayIndex omitted 0) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hC.ne'
  have identity := omitted_residual_eq_paired (q:=q) (C:=(C:ℝ)) (t:=(t:ℝ))
    z (fun j => (p.omittedBeta j : ℝ)) omitted
    (by exact_mod_cast valid.2.2.1)
    (by exact_mod_cast (rfl : C=1+p.omittedBeta (pairedRayIndex omitted 2)))
    (by exact_mod_cast ht)
  rw [identity]
  cases reverse
  · exact done
  · simpa [u, orientedRayCoordinates, pairedMomentResidual_neg] using done

theorem adaptiveCornerCheck_omitted_mixed {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p ∨
      ∃ omitted : Fin 3, ∃ reverse : Bool, quadraticOmittedValid r main p omitted reverse)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric | ⟨omitted, reverse, quadratic⟩
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)
  · exact Or.inr (omitted_residual_nonpos_of_quadratic_box (by linarith only [hq]) (by linarith only [hq'])
      (by linarith only [hq]) quadratic hx hy)

end HlawkaSchatten.Threshold






open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaLowerHigh9QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (178691/524288:ℚ) (1815858305998,1815858306022) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (345597/524288:ℚ) (5165612932472,5165612932498) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (702979/524288:ℚ) (15917707922526,15917707922578) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (661363/1048576:ℚ) (4816747451627,4816747451653) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (387213/1048576:ℚ) (2061892409566,2061892409591) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (137075/1048576:ℚ) (397613486684,397613486696) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1185651/1048576:ℚ) (12149790197694,12149790197713) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-41837/262144:ℚ), (1501557/16777216:ℚ), (-13783/16384:ℚ)]

private def mixed_000 : ℚ := (-1906715/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (2041373/4194304:ℚ) (3193910405215,3193910405243) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (55779/4194304:ℚ) (10624549015,10624549019) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (6235677/4194304:ℚ) (18748568622253,18748568622335) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (23423291/33554432:ℚ) (5656974473979,5656974474004) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6646075/33554432:ℚ) (768207765284,768207765301) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10131141/33554432:ℚ) (1498560996759,1498560996781) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (40200507/33554432:ℚ) (13316511068708,13316511068736) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2351609/8388608:ℚ), (226901/2097152:ℚ), (-14127079/16777216:ℚ)]

private def mixed_0010 : ℚ := (263827/1048576:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (9765715/16777216:ℚ) (4241394710778,4241394710805) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1377107/16777216:ℚ) (190161879846,190161879854) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2817197/16777216:ℚ) (591300590310,591300590324) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (22348627/16777216:ℚ) (15753493855117,15753493855168) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (13264065/16777216:ℚ) (6890730554376,6890730554396) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3513151/16777216:ℚ) (839023031192,839023031209) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (681153/16777216:ℚ) (62310889667,62310889672) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17458369/16777216:ℚ) (10651091887594,10651091887601) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-585105/2097152:ℚ), (-12065/131072:ℚ), (-3778857/4194304:ℚ)]

private def mixed_00110 : ℚ := (-541017/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (24553063/33554432:ℚ) (6095495405808,6095495405831) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (612761/33554432:ℚ) (17563377338,17563377342) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (41330279/33554432:ℚ) (13914523595370,13914523595404) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (27573881/33554432:ℚ) (7326200253068,7326200253086) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2408057/33554432:ℚ) (153699035771,153699035778) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (5980551/33554432:ℚ) (649904147193,649904147208) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (35962489/33554432:ℚ) (11161103468369,11161103468381) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2044529/4194304:ℚ), (21857/2097152:ℚ), (-14947255/16777216:ℚ)]

private def mixed_001110 : ℚ := (871043/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw59 := cornerPower qLo qHi (25857353/33554432:ℚ) (6616623262861,6616623262883) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (691529/33554432:ℚ) (21273998448,21273998452) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3502775/33554432:ℚ) (278366278834,278366278844) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (38440265/33554432:ℚ) (12404252814101,12404252814122) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (14777837/16777216:ℚ) (8178134777713,8178134777727) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1999379/16777216:ℚ) (343377933672,343377933683) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (97773/16777216:ℚ) (2873424420,2873424423) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16874989/16777216:ℚ) (10092524568179,10092524568182) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-116299/262144:ℚ), (-1227271/4194304:ℚ), (-7903001/8388608:ℚ)]

private def mixed_0011110 : ℚ := (-861627/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw56,pw68,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (28667391/33554432:ℚ) (7792005216460,7792005216476) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (692737/33554432:ℚ) (21332929803,21332929807) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (37055999/33554432:ℚ) (11703764352304,11703764352319) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (14972781/16777216:ℚ) (8349783921734,8349783921747) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (292717/16777216:ℚ) (16338225747,16338225750) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1804435/16777216:ℚ) (291847614340,291847614350) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (17069933/16777216:ℚ) (10277940812822,10277940812827) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(628669/1048576:ℚ), (-274529/2097152:ℚ), (-15540027/16777216:ℚ)]

private def mixed_00111110 : ℚ := (438357/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw46,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def pw80 := cornerPower qLo qHi (16391815/16777216:ℚ) (9638361432291,9638361432296) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (385401/16777216:ℚ) (25266917710,25266917714) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw80,pw81,pw81,pw80]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-282701/524288:ℚ), (-185229/524288:ℚ), (-8003207/8388608:ℚ)]

private def mixed_00111111 : ℚ := (-1949785/262144:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 2 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw68,pw83] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw84 := cornerPower qLo qHi (4348813/8388608:ℚ) (3530041569308,3530041569336) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8234099/8388608:ℚ) (9709643943136,9709643943141) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (8543117/8388608:ℚ) (10293501501110,10293501501115) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw84,pw85,pw84,pw86]⟩

private def pw87 := cornerPower qLo qHi (6825421/8388608:ℚ) (7211905639632,7211905639651) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (5757491/8388608:ℚ) (5507155849713,5507155849738) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2631117/8388608:ℚ) (1591814826267,1591814826290) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw87,pw88,pw89,pw87]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0100 : Fin 3 → ℚ := ![(-41837/262144:ℚ), (517875/2097152:ℚ), (-13783/16384:ℚ)]

private def mixed_0100 : ℚ := (-5595/131072:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw82,pw32,pw58] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw90 := cornerPower qLo qHi (2981661/4194304:ℚ) (5822452555674,5822452555698) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5406947/4194304:ℚ) (14955778129069,14955778129112) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw90,pw91,pw90,pw90]⟩

private def pw92 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (22092167/33554432:ℚ) (5155976884120,5155976884146) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (28239481/33554432:ℚ) (7608466220546,7608466220563) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (13703559/33554432:ℚ) (2418699437712,2418699437738) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (30480775/33554432:ℚ) (8587548533626,8587548533638) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw92,pw7,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (28470445/33554432:ℚ) (7707330674238,7707330674255) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (38638419/33554432:ℚ) (12505751378092,12505751378114) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (20081837/33554432:ℚ) (4432392699298,4432392699326) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw92,pw0,![pw97,pw98,pw99,pw99]⟩

private def pw100 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw100.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-582369/4194304:ℚ), (562401/2097152:ℚ), (-3316673/4194304:ℚ)]

private def mixed_01010 : ℚ := (39879/1048576:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw102,pw31,pw103] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw104 := cornerPower qLo qHi (12748095/16777216:ℚ) (6470744088292,6470744088314) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16612033/16777216:ℚ) (9844399746779,9844399746783) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (8553791/16777216:ℚ) (3437964371951,3437964371979) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw104,pw105,pw106,pw104]⟩

private def pw107 := cornerPower qLo qHi (15120777/16777216:ℚ) (8480971813868,8480971813880) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (14239351/16777216:ℚ) (7710873810456,7710873810472) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (6732169/16777216:ℚ) (2352120278774,2352120278800) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (10926473/16777216:ℚ) (5067768222193,5067768222219) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw92,![pw107,pw108,pw109,pw110]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(-1943519/4194304:ℚ), (545685/1048576:ℚ), (-8460187/8388608:ℚ)]

private def mixed_010110 : ℚ := (464153/1048576:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw82,pw32,pw111] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def pw112 := cornerPower qLo qHi (16596241/16777216:ℚ) (9829571090557,9829571090561) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16958191/16777216:ℚ) (10171507724175,10171507724179) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8207633/16777216:ℚ) (3220075287668,3220075287696) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw112,pw113,pw114,pw114]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw100.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_010111 : Fin 3 → ℚ := ![(-621041/4194304:ℚ), (645015/2097152:ℚ), (-3560561/4194304:ℚ)]

private def mixed_010111 : ℚ := (23327/1048576:ℚ)

private def form_010111 : CornerBilinear := cornerBilinearOf 2 shift_010111 mixed_010111

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111) (cross:=mixed_010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111) (ps:=profiles) box_010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw79,pw115,pw116] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private def pw117 := cornerPower qLo qHi (3002349/4194304:ℚ) (5886612620713,5886612620737) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (2240531/4194304:ℚ) (3701694125504,3701694125531) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (905197/4194304:ℚ) (880130042502,880130042519) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4050925/4194304:ℚ) (9463636024243,9463636024250) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (7356219/8388608:ℚ) (8120845856537,8120845856552) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (3129541/8388608:ℚ) (2095580694611,2095580694636) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1064763/8388608:ℚ) (379473149202,379473149213) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw121,pw122,pw123,pw121]⟩

private def gap13Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-585105/2097152:ℚ), (313997/1048576:ℚ), (-3778857/4194304:ℚ)]

private def mixed_011000 : ℚ := (-20785/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt24 pt8 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw124,pw56,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw125 := cornerPower qLo qHi (32243897/33554432:ℚ) (9388071705166,9388071705173) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (18087751/33554432:ℚ) (3755355277980,3755355278007) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7078073/33554432:ℚ) (848842468144,848842468161) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (23855289/33554432:ℚ) (5823226722295,5823226722319) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw125,pw126,pw127,pw128]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-1675651/4194304:ℚ), (919577/2097152:ℚ), (-7849297/8388608:ℚ)]

private def mixed_011001 : ℚ := (463871/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt17 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw18,pw19,pw129] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw130 := cornerPower qLo qHi (54295/65536:ℚ) (7421244102090,7421244102108) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (19433/65536:ℚ) (1456246084462,1456246084484) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (5143/65536:ℚ) (177092001992,177092002000) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (62487/65536:ℚ) (9272710909582,9272710909590) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (15394815/16777216:ℚ) (8725873389845,8725873389856) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3479553/16777216:ℚ) (826340925161,826340925178) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (714751/16777216:ℚ) (67252072610,67252072615) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw134,pw135,pw136,pw134]⟩

private def gap15Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-116299/262144:ℚ), (450075/1048576:ℚ), (-7903001/8388608:ℚ)]

private def mixed_01101000 : ℚ := (18477/131072:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt27 pt12 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw57,pw78,pw137] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw138 := cornerPower qLo qHi (32067113/33554432:ℚ) (9306621290244,9306621290252) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (9875927/33554432:ℚ) (1439170558878,1439170558900) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2706985/33554432:ℚ) (185019494256,185019494264) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (27872809/33554432:ℚ) (7452481627815,7452481627833) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw138,pw139,pw140,pw141]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01101001 : Fin 3 → ℚ := ![(-1241791/2097152:ℚ), (584011/1048576:ℚ), (-8036937/8388608:ℚ)]

private def mixed_01101001 : ℚ := (348353/262144:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw45,pw142,pw129] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw143 := cornerPower qLo qHi (31378965/33554432:ℚ) (8992070803654,8992070803663) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2175467/33554432:ℚ) (130843360737,130843360744) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (78315/33554432:ℚ) (673797453,673797456) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (33476117/33554432:ℚ) (9963032729328,9963032729332) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw67,pw3,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (8058987/8388608:ℚ) (9384403707551,9384403707558) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1378197/8388608:ℚ) (571201491204,571201491218) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (194667/8388608:ℚ) (25676814844,25676814848) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (7534699/8388608:ℚ) (8435342480930,8435342480943) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw152.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(-774715/1048576:ℚ), (808571/1048576:ℚ), (-1026565/1048576:ℚ)]

private def mixed_011010100 : ℚ := (376973/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw56,pw152,pw103] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw153 := cornerPower qLo qHi (15864701/16777216:ℚ) (9151755810079,9151755810088) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1961091/16777216:ℚ) (333014275428,333014275438) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (136061/16777216:ℚ) (4851379225,4851379228) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw153,pw154,pw155,pw153]⟩

private def pw156 := cornerPower qLo qHi (32153301/33554432:ℚ) (9346298316764,9346298316771) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1401131/33554432:ℚ) (65148879319,65148879324) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (352555/33554432:ℚ) (7313330782,7313330785) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (33201877/33554432:ℚ) (9833981171554,9833981171558) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw151,pw3,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (16285069/16777216:ℚ) (9539068568800,9539068568806) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1540723/16777216:ℚ) (227196317727,227196317736) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (32141/16777216:ℚ) (492731127,492731130) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (15760781/16777216:ℚ) (9056923341416,9056923341425) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw151,pw67,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw165 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw165.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw151.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw151 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-3907/8192:ℚ), (565339/1048576:ℚ), (-16150421/16777216:ℚ)]

private def mixed_01101010100 : ℚ := (-2075/1024:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw165,pw82] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw166 := cornerPower qLo qHi (32481531/33554432:ℚ) (9497969918230,9497969918236) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (2121477/33554432:ℚ) (125734117253,125734117260) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (24325/33554432:ℚ) (105608267,105608270) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw166,pw167,pw168,pw166]⟩

private def pw169 := cornerPower qLo qHi (32485817/33554432:ℚ) (9499956389174,9499956389180) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1068615/33554432:ℚ) (42405702499,42405702503) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (544327/33554432:ℚ) (14557655786,14557655790) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (33010105/33554432:ℚ) (9744106764262,9744106764267) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw164,pw3,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (32912405/33554432:ℚ) (9698436616544,9698436616549) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1690603/33554432:ℚ) (87736655843,87736655849) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (117739/33554432:ℚ) (1285840851,1285840854) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (32388117/33554432:ℚ) (9454712593895,9454712593901) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw164,pw151,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw178 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw178.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-17593/65536:ℚ), (-329/262144:ℚ), (-16041117/16777216:ℚ)]

private def mixed_0110101010100 : ℚ := (-49179/4096:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw165,pw82] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def pw179 := cornerPower qLo qHi (33294999/33554432:ℚ) (9877732777864,9877732777868) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1308009/33554432:ℚ) (58420769640,58420769646) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (259433/33554432:ℚ) (4497752772,4497752776) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (32246423/33554432:ℚ) (9389237416882,9389237416889) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw151,![pw179,pw180,pw181,pw182]⟩

private def gap22Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101 : Fin 3 → ℚ := ![(-35669/262144:ℚ), (12919/524288:ℚ), (-8003207/8388608:ℚ)]

private def mixed_0110101010101 : ℚ := (-84781/8192:ℚ)

private def form_0110101010101 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101 mixed_0110101010101

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101) (cross:=mixed_0110101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101) (ps:=profiles) box_0110101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt15 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw152,pw165,pw82] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw183 := cornerPower qLo qHi (16517275/16777216:ℚ) (9755546031498,9755546031502) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1308517/16777216:ℚ) (175370206038,175370206046) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2203/16777216:ℚ) (7041131,7041134) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (15730843/16777216:ℚ) (9029671031504,9029671031513) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw164,pw67,![pw183,pw184,pw185,pw186]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw165.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010110 : Fin 3 → ℚ := ![(-16899/32768:ℚ), (368605/524288:ℚ), (-4102595/4194304:ℚ)]

private def mixed_0110101010110 : ℚ := (-16769/4096:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw165,pw129] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private def box_01101010101110 : RayRectangle := box_0110101010111.half false false

private def pw187 := cornerPower qLo qHi (8277293/8388608:ℚ) (9790496726199,9790496726203) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (373459/8388608:ℚ) (72111948465,72111948471) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (45779/8388608:ℚ) (2589360137,2589360140) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (8080685/8388608:ℚ) (9424481764522,9424481764529) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw177,pw151,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (2080409/2097152:ℚ) (9873757398202,9873757398206) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (147815/2097152:ℚ) (149370083887,149370083894) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (359/2097152:ℚ) (10719696,10719699) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (1965721/2097152:ℚ) (9025054306711,9025054306720) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw177,pw67,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw196 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw196.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101110 : Fin 3 → ℚ := ![(-2617/32768:ℚ), (291689/524288:ℚ), (-4074031/4194304:ℚ)]

private def mixed_01101010101110 : ℚ := (-55227/4096:ℚ)

private def form_01101010101110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101110 mixed_01101010101110

private theorem check_01101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101110) (cross:=mixed_01101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101110) (ps:=profiles) box_01101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw165,pw129] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01101010101111 : RayRectangle := box_0110101010111.half false true

private def box_011010101011110 : RayRectangle := box_01101010101111.half true false

private def pw197 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2076375/2097152:ℚ) (9843429509696,9843429509700) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (119081/2097152:ℚ) (106040954976,106040954983) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (4393/2097152:ℚ) (567666879,567666882) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1994455/2097152:ℚ) (9235041162748,9235041162755) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw177,pw197,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (33429439/33554432:ℚ) (9941023211716,9941023211720) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1697857/33554432:ℚ) (88334076655,88334076661) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (124993/33554432:ℚ) (1413648132,1413648135) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31856575/33554432:ℚ) (9209961438044,9209961438052) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw197,![pw202,pw203,pw204,pw205]⟩

private def gap25Cap : ℚ := 4*(pw195.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw195 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw165.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011110 : Fin 3 → ℚ := ![(-11531/131072:ℚ), (15963/32768:ℚ), (-16248903/16777216:ℚ)]

private def mixed_011010101011110 : ℚ := (-5403/512:ℚ)

private def form_011010101011110 : CornerBilinear := cornerBilinearOf 2 shift_011010101011110 mixed_011010101011110

private theorem check_011010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011110) (cross:=mixed_011010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011110) (ps:=profiles) box_011010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt38 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw152,pw165,pw129] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_011010101011111 : RayRectangle := box_01101010101111.half true true

private theorem check_011010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010101011111) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101111 :=
  adaptiveCornerCheck_split box_01101010101111 true check_011010101011110 check_011010101011111

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_split box_0110101010111 false check_01101010101110 check_01101010101111

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw206 := cornerPower qLo qHi (32993175/33554432:ℚ) (9736187115491,9736187115496) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (4755561/33554432:ℚ) (451942336197,451942336210) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (487319/33554432:ℚ) (12216294502,12216294506) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (29847447/33554432:ℚ) (8306464704947,8306464704960) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw151,pw42,![pw206,pw207,pw208,pw209]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw152.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-399957/524288:ℚ), (88631/131072:ℚ), (-8147065/8388608:ℚ)]

private def mixed_01101010110 : ℚ := (83509/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw46,pw165,pw129] (by decide +kernel) (gx:=gap18Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101010111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def pw210 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (31416871/33554432:ℚ) (9009293511905,9009293511915) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (8429017/33554432:ℚ) (1119606352696,1119606352715) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (2056743/33554432:ℚ) (119707741324,119707741331) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (29319719/33554432:ℚ) (8074895446104,8074895446119) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw42,pw210,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (32815383/33554432:ℚ) (9653161814101,9653161814107) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (7030505/33554432:ℚ) (839818643369,839818643386) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1358103/33554432:ℚ) (62006468093,62006468098) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (28621079/33554432:ℚ) (7772063235673,7772063235689) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw67,pw210,![pw215,pw216,pw217,pw218]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw68.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0110101100 : Fin 3 → ℚ := ![(-246677/524288:ℚ), (516947/1048576:ℚ), (-30941/32768:ℚ)]

private def mixed_0110101100 : ℚ := (23903/32768:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt45 pt31 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw219,pw152,pw111] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101101) (main:=2) ![(97/8192:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def box_011011000 : RayRectangle := box_01101100.half false false

private def pw220 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7706091/8388608:ℚ) (8741480463438,8741480463449) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (3828245/8388608:ℚ) (2884156658311,2884156658338) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1414635/8388608:ℚ) (595321913491,595321913506) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (6657515/8388608:ℚ) (6932741956767,6932741956787) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw220,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (7683267/8388608:ℚ) (8700480348670,8700480348682) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (2802493/8388608:ℚ) (1759249569910,1759249569934) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (867523/8388608:ℚ) (274260865131,274260865141) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (7158979/8388608:ℚ) (7778450005275,7778450005291) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw210,pw15,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (16054189/16777216:ℚ) (9325610042048,9325610042055) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7014483/16777216:ℚ) (2510361692444,2510361692470) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2422701/16777216:ℚ) (465549315586,465549315598) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (12908461/16777216:ℚ) (6600232954890,6600232954912) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw210,pw220,![pw229,pw230,pw231,pw232]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw46.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_011011000 : Fin 3 → ℚ := ![(-76993/262144:ℚ), (99297/262144:ℚ), (-3818719/4194304:ℚ)]

private def mixed_011011000 : ℚ := (12089/65536:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw233,pw46,pw69] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011011001) (main:=2) ![(4705/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def box_0111000 : RayRectangle := box_011100.half false false

private def pw234 := cornerPower qLo qHi (14874879/16777216:ℚ) (8263416250573,8263416250587) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (10290945/16777216:ℚ) (4608594606616,4608594606643) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (4389119/16777216:ℚ) (1194012604280,1194012604300) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (12777727/16777216:ℚ) (6494599337065,6494599337086) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw220,pw7,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (32662917/33554432:ℚ) (9582172471556,9582172471561) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (26057339/33554432:ℚ) (6697915896701,6697915896722) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (11691397/33554432:ℚ) (1880493552255,1880493552279) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (20080005/33554432:ℚ) (4431751832657,4431751832685) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw220,pw92,![pw238,pw239,pw240,pw241]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw45.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0111000 : Fin 3 → ℚ := ![(-50543/262144:ℚ), (680639/2097152:ℚ), (-1831339/2097152:ℚ)]

private def mixed_0111000 : ℚ := (26711/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw101,pw242,pw55] (by decide +kernel) (gx:=gap31Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0111001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw243 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw243,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (6857979/8388608:ℚ) (7266506865638,7266506865657) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2663675/8388608:ℚ) (1623147351468,1623147351491) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (3627781/8388608:ℚ) (2648477225651,2648477225678) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8955131/8388608:ℚ) (11091351627781,11091351627791) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw246,pw247,pw248,pw249]⟩

private def shift_10000 : Fin 3 → ℚ := ![(138437/2097152:ℚ), (226901/2097152:ℚ), (-14127079/16777216:ℚ)]

private def mixed_10000 : ℚ := (91195/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw115,pw17,pw47] (by decide +kernel) (gx:=gap13Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw250 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw250,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (31919085/33554432:ℚ) (9238621447554,9238621447562) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (15141869/33554432:ℚ) (2833243254706,2833243254733) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (18412563/33554432:ℚ) (3862800465738,3862800465766) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw253,pw254,pw255,pw253]⟩

private def pw256 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-83527/524288:ℚ), (687075/4194304:ℚ), (-13181989/16777216:ℚ)]

private def mixed_10001 : ℚ := (-375351/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw100,pw116,pw256] (by decide +kernel) (gx:=gap14Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw257 := cornerPower qLo qHi (25419063/33554432:ℚ) (6439747079463,6439747079486) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (8641847/33554432:ℚ) (1164742526638,1164742526658) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (12329673/33554432:ℚ) (2045789507750,2045789507775) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (38001975/33554432:ℚ) (12180838100617,12180838100637) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (7361131/8388608:ℚ) (8129442101211,8129442101225) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1069675/8388608:ℚ) (382251522962,382251522973) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (2076053/8388608:ℚ) (1093445575088,1093445575107) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (8409707/8388608:ℚ) (10039894242455,10039894242458) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(175819/1048576:ℚ), (21857/2097152:ℚ), (-14947255/16777216:ℚ)]

private def mixed_1001000 : ℚ := (125129/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw219,pw45,pw265] (by decide +kernel) (gx:=gap15Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw266 := cornerPower qLo qHi (7925689/8388608:ℚ) (9139577504881,9139577504890) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (1634233/8388608:ℚ) (748308707007,748308707023) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (2560071/8388608:ℚ) (1524229183399,1524229183422) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw266,pw267,pw268,pw266]⟩

private def pw269 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(-406459/2097152:ℚ), (207111/2097152:ℚ), (-7094579/8388608:ℚ)]

private def mixed_1001001 : ℚ := (-245379/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt53 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw19,pw269,pw79] (by decide +kernel) (gx:=gap16Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw270 := cornerPower qLo qHi (7963517/8388608:ℚ) (9208812697210,9208812697218) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (623485/8388608:ℚ) (162477438909,162477438917) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1473667/8388608:ℚ) (635174148445,635174148459) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw270,pw271,pw272,pw270]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(150783/2097152:ℚ), (-274529/2097152:ℚ), (-15540027/16777216:ℚ)]

private def mixed_10010100 : ℚ := (-37863/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw142,pw43,pw273] (by decide +kernel) (gx:=gap15Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw274 := cornerPower qLo qHi (15728611/16777216:ℚ) (9027640474949,9027640474958) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (29/16777216:ℚ) (7359,7362) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1048605/16777216:ℚ) (123462201845,123462201852) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (16777187/16777216:ℚ) (9999972603386,9999972603389) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (30744323/33554432:ℚ) (8705531010810,8705531010821) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1384195/33554432:ℚ) (63905174374,63905174380) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (4907261/33554432:ℚ) (475004577157,475004577169) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (32841475/33554432:ℚ) (9665329820943,9665329820948) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (8038437/8388608:ℚ) (9346504257544,9346504257551) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (174117/8388608:ℚ) (21515323340,21515323344) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (874459/8388608:ℚ) (277744432293,277744432303) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw282,pw283,pw284,pw282]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(454285/1048576:ℚ), (-115771/262144:ℚ), (-8095833/8388608:ℚ)]

private def mixed_1001010100 : ℚ := (102235/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw152,pw142,pw103] (by decide +kernel) (gx:=gap19Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw285 := cornerPower qLo qHi (16117957/16777216:ℚ) (9384388019680,9384388019687) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (134971/16777216:ℚ) (4789924238,4789924241) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (659259/16777216:ℚ) (59166454194,59166454199) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (16642245/16777216:ℚ) (9872791735765,9872791735769) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw151,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (31662753/33554432:ℚ) (9121305747555,9121305747564) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (205473/33554432:ℚ) (3108033598,3108033601) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2940255/33554432:ℚ) (210919286127,210919286136) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (32711329/33554432:ℚ) (9604692514933,9604692514939) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw151,pw67,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (16255407/16777216:ℚ) (9511545027776,9511545027782) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2479/16777216:ℚ) (8489670,8489673) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1046097/16777216:ℚ) (122994504824,122994504831) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw293,pw294,pw295,pw293]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(180019/524288:ℚ), (-63601/131072:ℚ), (-8118695/8388608:ℚ)]

private def mixed_100101010100 : ℚ := (-69369/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw78,pw82] (by decide +kernel) (gx:=gap21Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw296 := cornerPower qLo qHi (8101611/8388608:ℚ) (9463193551039,9463193551045) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (24853/8388608:ℚ) (983380850,983380853) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (418069/8388608:ℚ) (86233968766,86233968772) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (8232683/8388608:ℚ) (9706997591078,9706997591083) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw164,pw151,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (16525759/16777216:ℚ) (9763489278534,9763489278539) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (251457/16777216:ℚ) (12841696012,12841696015) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (513601/16777216:ℚ) (39830680974,39830680979) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (16263615/16777216:ℚ) (9519158340855,9519158340861) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw164,pw3,![pw300,pw301,pw302,pw303]⟩

private def gap32Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(-359/16384:ℚ), (-5857/131072:ℚ), (-8003207/8388608:ℚ)]

private def mixed_1001010101010 : ℚ := (-48679/4096:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt15 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw82] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def pw304 := cornerPower qLo qHi (8343629/8388608:ℚ) (9915149040263,9915149040267) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (44979/8388608:ℚ) (2518008448,2518008451) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (307123/8388608:ℚ) (52892662893,52892662897) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (8081485/8388608:ℚ) (9425960637436,9425960637443) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw151,pw3,![pw304,pw305,pw306,pw307]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw178.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011 : Fin 3 → ℚ := ![(-30427/131072:ℚ), (48921/262144:ℚ), (-1993913/2097152:ℚ)]

private def mixed_1001010101011 : ℚ := (-54657/2048:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw82] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw308 := cornerPower qLo qHi (32814261/33554432:ℚ) (9652638696161,9652638696167) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (308405/33554432:ℚ) (5915891896,5915891899) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (2837323/33554432:ℚ) (199336609268,199336609276) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (31765685/33554432:ℚ) (9168348237329,9168348237337) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw67,pw151,![pw308,pw309,pw310,pw311]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(408389/524288:ℚ), (-511321/524288:ℚ), (-514555/524288:ℚ)]

private def mixed_100101010110 : ℚ := (46887/4096:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt62 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw68,pw82] (by decide +kernel) (gx:=gap23Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw312 := cornerPower qLo qHi (33000255/33554432:ℚ) (9739498764542,9739498764547) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (29889/33554432:ℚ) (146381551,146381554) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1602753/33554432:ℚ) (80621247235,80621247241) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (32475967/33554432:ℚ) (9495391349857,9495391349863) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw151,pw164,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (33175179/33554432:ℚ) (9821450847798,9821450847802) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (145035/33554432:ℚ) (1789408511,1789408514) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (2476405/33554432:ℚ) (160670527213,160670527220) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (31602315/33554432:ℚ) (9093725711946,9093725711955) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw67,pw164,![pw316,pw317,pw318,pw319]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(477887/524288:ℚ), (-88955/65536:ℚ), (-16666079/16777216:ℚ)]

private def mixed_1001010101110 : ℚ := (128523/8192:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw78,pw82] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def pw320 := cornerPower qLo qHi (33198059/33554432:ℚ) (9832188886660,9832188886664) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (94229/33554432:ℚ) (903367924,903367927) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1404949/33554432:ℚ) (65430476943,65430476948) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (32411627/33554432:ℚ) (9465592532324,9465592532330) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw151,pw177,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (521391/524288:ℚ) (9912563133351,9912563133354) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1199/524288:ℚ) (652392727,652392730) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (35665/524288:ℚ) (141198273515,141198273523) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (492719/524288:ℚ) (9062595534358,9062595534367) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw67,pw177,![pw324,pw325,pw326,pw327]⟩

private def shift_10010101011110 : Fin 3 → ℚ := ![(178641/262144:ℚ), (-70691/131072:ℚ), (-16451641/16777216:ℚ)]

private def mixed_10010101011110 : ℚ := (3959/4096:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw78,pw129] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def pw328 := cornerPower qLo qHi (33292073/33554432:ℚ) (9876356961670,9876356961674) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (215/33554432:ℚ) (58720,58723) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1835223/33554432:ℚ) (99926474412,99926474418) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (31981353/33554432:ℚ) (9267203164059,9267203164066) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw197,pw177,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (4189917/4194304:ℚ) (9983427278849,9983427278852) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (4387/4194304:ℚ) (188812836,188812839) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (200995/4194304:ℚ) (81036776650,81036776656) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (3993309/4194304:ℚ) (9251188376314,9251188376322) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw197,pw3,![pw332,pw333,pw334,pw335]⟩

private def shift_100101010111110 : Fin 3 → ℚ := ![(29331/65536:ℚ), (56227/131072:ℚ), (-4076915/4194304:ℚ)]

private def mixed_100101010111110 : ℚ := (-25403/1024:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 2 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt68 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw129] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private theorem check_100101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101010111111) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 true check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw336 := cornerPower qLo qHi (32979853/33554432:ℚ) (9729956916376,9729956916381) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1522573/33554432:ℚ) (74322980346,74322980351) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (4768883/33554432:ℚ) (453950620728,453950620741) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (30882701/33554432:ℚ) (8767716257866,8767716257877) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw42,pw67,![pw336,pw337,pw338,pw339]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(506111/1048576:ℚ), (-644489/1048576:ℚ), (-4060873/4194304:ℚ)]

private def mixed_1001010110 : ℚ := (35455/8192:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt59 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw46,pw82] (by decide +kernel) (gx:=gap27Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def pw340 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16277917/16777216:ℚ) (9532429501477,9532429501484) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (549277/16777216:ℚ) (44304112379,44304112384) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (2072163/16777216:ℚ) (363400006151,363400006162) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (15753629/16777216:ℚ) (9050410180529,9050410180538) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw340,pw67,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (4146775/4194304:ℚ) (9820991480254,9820991480258) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (83543/4194304:ℚ) (20154651061,20154651065) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (440745/4194304:ℚ) (281292247458,281292247468) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (3884631/4194304:ℚ) (8855328738968,8855328738978) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw340,pw151,![pw345,pw346,pw347,pw348]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw152.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011100 : Fin 3 → ℚ := ![(6453/16384:ℚ), (-220519/524288:ℚ), (-8030987/8388608:ℚ)]

private def mixed_100101011100 : ℚ := (42147/16384:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 2 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt69 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw152,pw68,pw129] (by decide +kernel) (gx:=gap35Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private def box_1001010111010 : RayRectangle := box_100101011101.half true false

private def pw349 := cornerPower qLo qHi (32860479/33554432:ℚ) (9674195898549,9674195898554) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (878911/33554432:ℚ) (31109884928,31109884932) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (3839681/33554432:ℚ) (321980470102,321980470113) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (31287615/33554432:ℚ) (8950615647820,8950615647829) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw340,pw197,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (33272915/33554432:ℚ) (9867350545878,9867350545882) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (1291347/33554432:ℚ) (57245659183,57245659188) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (4475821/33554432:ℚ) (410537160158,410537160170) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (30651475/33554432:ℚ) (8663897988683,8663897988695) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw42,pw197,![pw353,pw354,pw355,pw356]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw78.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw357 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw357.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111010 : Fin 3 → ℚ := ![(146601/524288:ℚ), (-38625/131072:ℚ), (-15864137/16777216:ℚ)]

private def mixed_1001010111010 : ℚ := (11583/8192:ℚ)

private def form_1001010111010 : CornerBilinear := cornerBilinearOf 2 shift_1001010111010 mixed_1001010111010

private theorem check_1001010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111010) (cross:=mixed_1001010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111010) (ps:=profiles) box_1001010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw152,pw142,pw129] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1001010111011 : RayRectangle := box_100101011101.half true true

private theorem check_1001010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001010111011) (main:=2) ![(11877/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_split box_100101011101 true check_1001010111010 check_1001010111011

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def box_10010101111000 : RayRectangle := box_1001010111100.half false false

private def pw358 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (32987893/33554432:ℚ) (9733716746353,9733716746358) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (482037/33554432:ℚ) (12007094115,12007094119) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (3187979/33554432:ℚ) (239771050574,239771050583) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (31415029/33554432:ℚ) (9008456312373,9008456312383) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw358,pw151,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (33327589/33554432:ℚ) (9893061498791,9893061498795) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (297445/33554432:ℚ) (5586154713,5586154716) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2848283/33554432:ℚ) (200558403186,200558403195) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (31230437/33554432:ℚ) (8924703933529,8924703933539) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw358,pw164,![pw363,pw364,pw365,pw366]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw152.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111000 : Fin 3 → ℚ := ![(32739/65536:ℚ), (-91831/131072:ℚ), (-16234129/16777216:ℚ)]

private def mixed_10010101111000 : ℚ := (10611/2048:ℚ)

private def form_10010101111000 : CornerBilinear := cornerBilinearOf 2 shift_10010101111000 mixed_10010101111000

private theorem check_10010101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111000) (cross:=mixed_10010101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111000) (ps:=profiles) box_10010101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw68,pw129] (by decide +kernel) (gx:=gap38Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10010101111001 : RayRectangle := box_1001010111100.half false true

private theorem check_10010101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101111001) (main:=2) ![(1109/65536:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_split box_1001010111100 false check_10010101111000 check_10010101111001

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001010111101) (main:=2) ![(11877/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101011111) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw367 := cornerPower qLo qHi (30718373/33554432:ℚ) (8693887620776,8693887620787) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (5552549/33554432:ℚ) (577744968651,577744968665) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (9127515/33554432:ℚ) (1270183374721,1270183374741) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (32815525/33554432:ℚ) (9653228020505,9653228020510) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw210,pw15,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (32784557/33554432:ℚ) (9638793397217,9638793397223) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (3424429/33554432:ℚ) (268562785777,268562785787) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (7061331/33554432:ℚ) (845662390403,845662390420) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (30687405/33554432:ℚ) (8680000255128,8680000255139) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw210,pw42,![pw371,pw372,pw373,pw374]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(461447/1048576:ℚ), (-124889/262144:ℚ), (-8156069/8388608:ℚ)]

private def mixed_100101100 : ℚ := (5365/2048:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw46,pw219,pw103] (by decide +kernel) (gx:=gap28Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw375 := cornerPower qLo qHi (31737629/33554432:ℚ) (9155517092622,9155517092630) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (4474653/33554432:ℚ) (410367371589,410367371601) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (8108259/33554432:ℚ) (1052833798734,1052833798753) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw210,pw210,![pw375,pw376,pw377,pw375]⟩

private def pw378 := cornerPower qLo qHi (8176941/8388608:ℚ) (9603033501285,9603033501291) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (1361197/8388608:ℚ) (560074606352,560074606366) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (2308819/8388608:ℚ) (1294033414849,1294033414869) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (7652653/8388608:ℚ) (8645598380711,8645598380722) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw210,![pw378,pw379,pw380,pw381]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011010 : Fin 3 → ℚ := ![(121185/1048576:ℚ), (-839/65536:ℚ), (-1904501/2097152:ℚ)]

private def mixed_1001011010 : ℚ := (1781/8192:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt58 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw56,pw57,pw82] (by decide +kernel) (gx:=gap39Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half false false

private def pw382 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (16110663/16777216:ℚ) (9377657893234,9377657893241) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (2479175/16777216:ℚ) (482866405429,482866405442) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (4336569/16777216:ℚ) (1171433992306,1171433992326) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (15586375/16777216:ℚ) (8898589659953,8898589659963) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw382,pw210,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (8314459/8388608:ℚ) (9860263852112,9860263852116) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (974427/8388608:ℚ) (329726780929,329726780940) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (1909157/8388608:ℚ) (957435707508,957435707526) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (7528027/8388608:ℚ) (8423506634164,8423506634176) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw382,pw42,![pw387,pw388,pw389,pw390]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw46.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010110110 : Fin 3 → ℚ := ![(71845/524288:ℚ), (-15215/262144:ℚ), (-15386539/16777216:ℚ)]

private def mixed_10010110110 : ℚ := (5209/16384:ℚ)

private def form_10010110110 : CornerBilinear := cornerBilinearOf 2 shift_10010110110 mixed_10010110110

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110110) (cross:=mixed_10010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110110) (ps:=profiles) box_10010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt84 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw142,pw219,pw129] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_10010110111 : RayRectangle := box_1001011011.half false true

private def box_100101101110 : RayRectangle := box_10010110111.half true false

private def pw391 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (32736101/33554432:ℚ) (9616223369971,9616223369976) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (4424549/33554432:ℚ) (403108351750,403108351761) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (8158363/33554432:ℚ) (1063163960971,1063163960990) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (30638949/33554432:ℚ) (8658286973608,8658286973619) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw382,pw391,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (4152297/4194304:ℚ) (9841727688277,9841727688281) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (613353/4194304:ℚ) (474937535034,474937535047) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1090583/4194304:ℚ) (1182483434159,1182483434179) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (3759081/4194304:ℚ) (8406017781556,8406017781568) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw15,pw391,![pw396,pw397,pw398,pw399]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw142.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101110 : Fin 3 → ℚ := ![(15707/131072:ℚ), (-4907/131072:ℚ), (-3825635/4194304:ℚ)]

private def mixed_100101101110 : ℚ := (4163/16384:ℚ)

private def form_100101101110 : CornerBilinear := cornerBilinearOf 2 shift_100101101110 mixed_100101101110

private theorem check_100101101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101110) (cross:=mixed_100101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101110) (ps:=profiles) box_100101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw46,pw219,pw111] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_100101101111 : RayRectangle := box_10010110111.half true true

private theorem check_100101101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101101111) (main:=2) ![(46077/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_split box_10010110111 true check_100101101110 check_100101101111

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 false check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw400 := cornerPower qLo qHi (8102223/8388608:ℚ) (9464326593916,9464326593922) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (500047/8388608:ℚ) (114532724550,114532724557) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (1334961/8388608:ℚ) (543061653158,543061653171) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (7840079/8388608:ℚ) (8983602037536,8983602037546) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw42,pw340,![pw400,pw401,pw402,pw403]⟩

private def pw404 := cornerPower qLo qHi (33321097/33554432:ℚ) (9890007284042,9890007284046) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (2912393/33554432:ℚ) (207760242381,207760242389) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (6524791/33554432:ℚ) (746107077495,746107077511) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (30175369/33554432:ℚ) (8451572180699,8451572180712) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw210,pw340,![pw404,pw405,pw406,pw407]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw78.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111000 : Fin 3 → ℚ := ![(191223/1048576:ℚ), (-2097/16384:ℚ), (-7790721/8388608:ℚ)]

private def mixed_10010111000 : ℚ := (4571/8192:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt91 pt84 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw56,pw129] (by decide +kernel) (gx:=gap28Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private def box_100101110010 : RayRectangle := box_10010111001.half false false

private def pw408 := cornerPower qLo qHi (16430493/16777216:ℚ) (9674432474120,9674432474126) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (1226141/16777216:ℚ) (158196958025,158196958032) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (2968163/16777216:ℚ) (642303446160,642303446175) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (15381917/16777216:ℚ) (8714289101744,8714289101755) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw391,pw340,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (16709379/16777216:ℚ) (9935989453896,9935989453900) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (980739/16777216:ℚ) (111039480006,111039480013) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (2689277/16777216:ℚ) (549314555720,549314555734) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (15136515/16777216:ℚ) (8494966791630,8494966791642) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw391,pw67,![pw412,pw413,pw414,pw415]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw68.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw152.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110010 : Fin 3 → ℚ := ![(111761/524288:ℚ), (-99429/524288:ℚ), (-15694451/16777216:ℚ)]

private def mixed_100101110010 : ℚ := (13189/16384:ℚ)

private def form_100101110010 : CornerBilinear := cornerBilinearOf 2 shift_100101110010 mixed_100101110010

private theorem check_100101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110010) (cross:=mixed_100101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110010) (ps:=profiles) box_100101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt76 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw46,pw111] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_100101110011 : RayRectangle := box_10010111001.half false true

private theorem check_100101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101110011) (main:=2) ![(53791/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_split box_10010111001 false check_100101110010 check_100101110011

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001011101) (main:=2) ![(72011/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101111) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def pw416 := cornerPower qLo qHi (7411167/8388608:ℚ) (8217198647330,8217198647344) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (2168287/8388608:ℚ) (1171436133030,1171436133050) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (3074593/8388608:ℚ) (2037563977775,2037563977800) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (8459743/8388608:ℚ) (10134737034876,10134737034880) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw15,pw220,![pw416,pw417,pw418,pw419]⟩

private def pw420 := cornerPower qLo qHi (29878515/33554432:ℚ) (8320172686160,8320172686173) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (13101299/33554432:ℚ) (2252397287957,2252397287982) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (16258829/33554432:ℚ) (3171572941128,3171572941156) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (34072819/33554432:ℚ) (10245967101980,10245967101985) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw220,pw7,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (248141/262144:ℚ) (9166684515847,9166684515855) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (84301/262144:ℚ) (1656065733916,1656065733939) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (112307/262144:ℚ) (2609292993725,2609292993751) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw220,pw220,![pw424,pw425,pw426,pw424]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(967429/2097152:ℚ), (-387019/1048576:ℚ), (-8623131/8388608:ℚ)]

private def mixed_10011000 : ℚ := (329219/262144:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw242,pw16,pw273] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw427 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (30752313/33554432:ℚ) (8709117166272,8709117166283) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (9780793/33554432:ℚ) (1417259560133,1417259560155) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (13287879/33554432:ℚ) (2303449716509,2303449716535) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (32849465/33554432:ℚ) (9669057089592,9669057089597) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw427,pw220,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (2043363/2097152:ℚ) (9596539934149,9596539934154) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (470499/2097152:ℚ) (935936708206,935936708224) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (709149/2097152:ℚ) (1793300963135,1793300963159) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1912291/2097152:ℚ) (8639351760860,8639351760872) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw427,pw15,![pw432,pw433,pw434,pw435]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110010 : Fin 3 → ℚ := ![(145355/524288:ℚ), (-106827/524288:ℚ), (-4002563/4194304:ℚ)]

private def mixed_100110010 : ℚ := (116593/131072:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt58 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw57,pw242,pw103] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw436 := cornerPower qLo qHi (3964519/4194304:ℚ) (9145699273340,9145699273348) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (1080935/4194304:ℚ) (1165946078708,1165946078728) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (1540505/4194304:ℚ) (2044308320070,2044308320095) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw427,pw427,![pw436,pw437,pw438,pw436]⟩

private def pw439 := cornerPower qLo qHi (8179971/8388608:ℚ) (9608674113763,9608674113768) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (2412803/8388608:ℚ) (1387614905168,1387614905189) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (3354365/8388608:ℚ) (2339153864304,2339153864329) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (7655683/8388608:ℚ) (8651024570051,8651024570063) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw220,pw427,![pw439,pw440,pw441,pw442]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw57.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw57.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100110 : Fin 3 → ℚ := ![(74859/1048576:ℚ), (27361/524288:ℚ), (-7444773/8388608:ℚ)]

private def mixed_1001100110 : ℚ := (6003/65536:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 2 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt100 pt97 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw19,pw269,pw82] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def box_10011001110 : RayRectangle := box_1001100111.half false false

private def pw443 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (4027199/4194304:ℚ) (9375935510907,9375935510914) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1143615/4194304:ℚ) (1274907765098,1274907765119) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (1608897/4194304:ℚ) (2190014141586,2190014141611) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (3896127/4194304:ℚ) (8896900292382,8896900292392) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw443,pw427,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (8297841/8388608:ℚ) (9829046341875,9829046341879) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (2006385/8388608:ℚ) (1035860868396,1035860868415) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (2974351/8388608:ℚ) (1933281340109,1933281340134) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (7511409/8388608:ℚ) (8394053675846,8394053675858) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw443,pw15,![pw448,pw449,pw450,pw451]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw57.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011001110 : Fin 3 → ℚ := ![(10567/131072:ℚ), (2005/65536:ℚ), (-1875877/2097152:ℚ)]

private def mixed_10011001110 : ℚ := (971/8192:ℚ)

private def form_10011001110 : CornerBilinear := cornerBilinearOf 2 shift_10011001110 mixed_10011001110

private theorem check_10011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011001110) (cross:=mixed_10011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011001110) (ps:=profiles) box_10011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt99 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw219,pw242,pw129] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_10011001111 : RayRectangle := box_1001100111.half false true

private def box_100110011110 : RayRectangle := box_10011001111.half true false

private def pw452 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (32702741/33554432:ℚ) (9600696170119,9600696170124) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (8585493/33554432:ℚ) (1152727154319,1152727154339) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (12386027/33554432:ℚ) (2060629475083,2060629475108) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (30605589/33554432:ℚ) (8643349924833,8643349924845) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw443,pw452,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (33203343/33554432:ℚ) (9834669388412,9834669388416) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (9086095/33554432:ℚ) (1261059784147,1261059784167) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (12934001/33554432:ℚ) (2206980917603,2206980917629) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (30057615/33554432:ℚ) (8399358616555,8399358616568) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw220,pw452,![pw457,pw458,pw459,pw460]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (3/8:ℚ) pw19.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw219.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw219 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110011110 : Fin 3 → ℚ := ![(2431/32768:ℚ), (20549/524288:ℚ), (-7476277/8388608:ℚ)]

private def mixed_100110011110 : ℚ := (845/8192:ℚ)

private def form_100110011110 : CornerBilinear := cornerBilinearOf 2 shift_100110011110 mixed_100110011110

private theorem check_100110011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110011110) (cross:=mixed_100110011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110011110) (ps:=profiles) box_100110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw57,pw242,pw111] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_100110011111 : RayRectangle := box_10011001111.half true true

private theorem check_100110011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110011111) (main:=2) ![(189927/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (17589/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001111 :=
  adaptiveCornerCheck_split box_10011001111 true check_100110011110 check_100110011111

private theorem check_1001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100111 :=
  adaptiveCornerCheck_split box_1001100111 false check_10011001110 check_10011001111

private theorem check_100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011 :=
  adaptiveCornerCheck_split box_100110011 true check_1001100110 check_1001100111

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_split box_10011001 false check_100110010 check_100110011

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def box_100110100 : RayRectangle := box_10011010.half false false

private def pw461 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (15449141/16777216:ℚ) (8774728382162,8774728382173) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (7060533/16777216:ℚ) (2536532770263,2536532770289) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (8668107/16777216:ℚ) (3511071531300,3511071531328) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (16497717/16777216:ℚ) (9737243710903,9737243710908) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw461,pw7,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (32774073/33554432:ℚ) (9633908462863,9633908462868) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (11802553/33554432:ℚ) (1908909474724,1908909474748) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (15460423/33554432:ℚ) (2928295608583,2928295608610) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (30676921/33554432:ℚ) (8675300641261,8675300641273) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw461,pw220,![pw466,pw467,pw468,pw469]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw45.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110100 : Fin 3 → ℚ := ![(59777/1048576:ℚ), (167167/2097152:ℚ), (-14702637/16777216:ℚ)]

private def mixed_100110100 : ℚ := (3871/65536:ℚ)

private def form_100110100 : CornerBilinear := cornerBilinearOf 2 shift_100110100 mixed_100110100

private theorem check_100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110100) (cross:=mixed_100110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110100) (ps:=profiles) box_100110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw269,pw32,pw103] (by decide +kernel) (gx:=gap55Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def pw470 := cornerPower qLo qHi (31831551/33554432:ℚ) (9198497478320,9198497478328) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (12957183/33554432:ℚ) (2213253742030,2213253742056) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (16402945/33554432:ℚ) (3216245385425,3216245385453) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw461,pw461,![pw470,pw471,pw472,pw470]⟩

private def pw473 := cornerPower qLo qHi (16424625/16777216:ℚ) (9668956786934,9668956786939) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (6987441/16777216:ℚ) (2495039948537,2495039948564) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (8741199/16777216:ℚ) (3558112123916,3558112123944) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (15376049/16777216:ℚ) (8709020660584,8709020660595) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw7,pw461,![pw473,pw474,pw475,pw476]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw269.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw269 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw269.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw269 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101010 : Fin 3 → ℚ := ![(52605/1048576:ℚ), (93579/1048576:ℚ), (-14615421/16777216:ℚ)]

private def mixed_1001101010 : ℚ := (97/2048:ℚ)

private def form_1001101010 : CornerBilinear := cornerBilinearOf 2 shift_1001101010 mixed_1001101010

private theorem check_1001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101010) (cross:=mixed_1001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101010) (ps:=profiles) box_1001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt108 pt55 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw233,pw124,pw82] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def pw477 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (32340237/33554432:ℚ) (9432569010316,9432569010322) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (13465869/33554432:ℚ) (2352544198032,2352544198058) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (16942835/33554432:ℚ) (3385637756700,3385637756727) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (31291661/33554432:ℚ) (8952450249323,8952450249332) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw477,pw461,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower qLo qHi (33280823/33554432:ℚ) (9871067828200,9871067828204) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (12309303/33554432:ℚ) (2040435124495,2040435124520) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (16002249/33554432:ℚ) (3092611761890,3092611761918) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (30135095/33554432:ℚ) (8433700760137,8433700760149) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw477,pw220,![pw482,pw483,pw484,pw485]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw269.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw269 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw45.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010110 : Fin 3 → ℚ := ![(14577/262144:ℚ), (39475/524288:ℚ), (-14720113/16777216:ℚ)]

private def mixed_10011010110 : ℚ := (121/2048:ℚ)

private def form_10011010110 : CornerBilinear := cornerBilinearOf 2 shift_10011010110 mixed_10011010110

private theorem check_10011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010110) (cross:=mixed_10011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010110) (ps:=profiles) box_10011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt107 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw242,pw32,pw129] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private def box_100110101110 : RayRectangle := box_10011010111.half true false

private def pw486 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (16404685/16777216:ℚ) (9650358453099,9650358453104) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (6443213/16777216:ℚ) (2194128176508,2194128176534) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (8236851/16777216:ℚ) (3238262632434,3238262632462) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (15356109/16777216:ℚ) (8691126805123,8691126805135) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw477,pw486,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (33317515/33554432:ℚ) (9888322251711,9888322251714) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (13394571/33554432:ℚ) (2332832402825,2332832402850) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (17014133/33554432:ℚ) (3408246927762,3408246927789) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (30171787/33554432:ℚ) (8449982117415,8449982117428) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw7,pw486,![pw491,pw492,pw493,pw494]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (15/32:ℚ) (1/2:ℚ) pw233.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((15/32:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw242.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110101110 : Fin 3 → ℚ := ![(27427/524288:ℚ), (42135/524288:ℚ), (-917373/1048576:ℚ)]

private def mixed_100110101110 : ℚ := (217/4096:ℚ)

private def form_100110101110 : CornerBilinear := cornerBilinearOf 2 shift_100110101110 mixed_100110101110

private theorem check_100110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110101110) (cross:=mixed_100110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110101110) (ps:=profiles) box_100110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt112 pt109 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw269,pw32,pw111] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_100110101111 : RayRectangle := box_10011010111.half true true

private theorem check_100110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110101111) (main:=2) ![(311965/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (125939/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010111 :=
  adaptiveCornerCheck_split box_10011010111 true check_100110101110 check_100110101111

private theorem check_1001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101011 :=
  adaptiveCornerCheck_split box_1001101011 false check_10011010110 check_10011010111

private theorem check_100110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101 :=
  adaptiveCornerCheck_split box_100110101 true check_1001101010 check_1001101011

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_split box_10011010 false check_100110100 check_100110101

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half true false

private def box_1001101100 : RayRectangle := box_100110110.half false false

private def box_10011011000 : RayRectangle := box_1001101100.half false false

private def pw495 := cornerPower qLo qHi (4033475/4194304:ℚ) (9399104725549,9399104725556) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (1412035/4194304:ℚ) (1780765930384,1780765930407) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (1864765/4194304:ℚ) (2767173980982,2767173981009) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (3902403/4194304:ℚ) (8919625719989,8919625719998) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw486,pw220,![pw495,pw496,pw497,pw498]⟩

private def pw499 := cornerPower qLo qHi (8305737/8388608:ℚ) (9843874706067,9843874706071) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (2538569/8388608:ℚ) (1503988429324,1503988429346) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (3490743/8388608:ℚ) (2491670554319,2491670554345) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (7519305/8388608:ℚ) (8408043425721,8408043425734) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw486,pw427,![pw499,pw500,pw501,pw502]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw45.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011000 : Fin 3 → ℚ := ![(4333/65536:ℚ), (14621/262144:ℚ), (-1857045/2097152:ℚ)]

private def mixed_10011011000 : ℚ := (21/256:ℚ)

private def form_10011011000 : CornerBilinear := cornerBilinearOf 2 shift_10011011000 mixed_10011011000

private theorem check_10011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011000) (cross:=mixed_10011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011000) (ps:=profiles) box_10011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt101 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw19,pw233,pw129] (by decide +kernel) (gx:=gap62Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_10011011001 : RayRectangle := box_1001101100.half false true

private def box_100110110010 : RayRectangle := box_10011011001.half true false

private def pw503 := cornerPower qLo qHi (16371993/16777216:ℚ) (9619894746045,9619894746051) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (5361945/16777216:ℚ) (1639885306288,1639885306311) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (7220967/16777216:ℚ) (2628490068178,2628490068205) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (15323417/16777216:ℚ) (8661818898738,8661818898749) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw486,pw443,![pw503,pw504,pw505,pw506]⟩

private def pw507 := cornerPower qLo qHi (33249067/33554432:ℚ) (9856143539987,9856143539991) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (11228971/33554432:ℚ) (1763977682814,1763977682838) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (14985429/33554432:ℚ) (2786988652589,2786988652616) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (30103339/33554432:ℚ) (8419619013957,8419619013970) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw461,pw443,![pw507,pw508,pw509,pw510]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (13/32:ℚ) (7/16:ℚ) pw242.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((13/32:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw19.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110010 : Fin 3 → ℚ := ![(32319/524288:ℚ), (16303/262144:ℚ), (-14809219/16777216:ℚ)]

private def mixed_100110110010 : ℚ := (149/2048:ℚ)

private def form_100110110010 : CornerBilinear := cornerBilinearOf 2 shift_100110110010 mixed_100110110010

private theorem check_100110110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110010) (cross:=mixed_100110110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110010) (ps:=profiles) box_100110110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt107 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw45,pw233,pw111] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_100110110011 : RayRectangle := box_10011011001.half true true

private theorem check_100110110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110110011) (main:=2) ![(62031/262144:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (193339/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011001 :=
  adaptiveCornerCheck_split box_10011011001 true check_100110110010 check_100110110011

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_split box_1001101100 false check_10011011000 check_10011011001

private def box_1001101101 : RayRectangle := box_100110110.half false true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001101101) (main:=2) ![(4365/16384:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 false check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half true true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110111) (main:=2) ![(109149/524288:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 true check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def box_10011100000 : RayRectangle := box_1001110000.half false false

private def pw511 := cornerPower qLo qHi (16098775/16777216:ℚ) (9366692732294,9366692732301) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (3515863/16777216:ℚ) (840049826267,840049826284) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (5397033/16777216:ℚ) (1656926436961,1656926436984) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (15574487/16777216:ℚ) (8887834745904,8887834745914) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw452,pw15,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (33196563/33554432:ℚ) (9831486651805,9831486651809) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (5933587/33554432:ℚ) (641833795521,641833795536) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (9795053/33554432:ℚ) (1420535975561,1420535975582) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (30050835/33554432:ℚ) (8396355918670,8396355918683) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw452,pw210,![pw515,pw516,pw517,pw518]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw43.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100000 : Fin 3 → ℚ := ![(26737/262144:ℚ), (-549/131072:ℚ), (-3794765/4194304:ℚ)]

private def mixed_10011100000 : ℚ := (5995/32768:ℚ)

private def form_10011100000 : CornerBilinear := cornerBilinearOf 2 shift_10011100000 mixed_10011100000

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100000) (cross:=mixed_10011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100000) (ps:=profiles) box_10011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt86 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw56,pw19,pw129] (by decide +kernel) (gx:=gap65Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_10011100001 : RayRectangle := box_1001110000.half false true

private def box_100111000010 : RayRectangle := box_10011100001.half true false

private def pw519 := cornerPower qLo qHi (32694733/33554432:ℚ) (9596970275902,9596970275908) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (6480333/33554432:ℚ) (738065591916,738065591932) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (10296883/33554432:ℚ) (1537603357944,1537603357967) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (30597581/33554432:ℚ) (8639765733614,8639765733625) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw452,pw382,![pw519,pw520,pw521,pw522]⟩

private def pw523 := cornerPower qLo qHi (16594229/16777216:ℚ) (9827682419159,9827682419163) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (3487029/16777216:ℚ) (829156692967,829156692984) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (5425867/16777216:ℚ) (1670978808975,1670978808998) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (15021365/16777216:ℚ) (8392766930352,8392766930365) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw427,pw382,![pw523,pw524,pw525,pw526]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (5/16:ℚ) pw219.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw219 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw56.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000010 : Fin 3 → ℚ := ![(24147/262144:ℚ), (1077/131072:ℚ), (-3778463/4194304:ℚ)]

private def mixed_100111000010 : ℚ := (2533/16384:ℚ)

private def form_100111000010 : CornerBilinear := cornerBilinearOf 2 shift_100111000010 mixed_100111000010

private theorem check_100111000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000010) (cross:=mixed_100111000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000010) (ps:=profiles) box_100111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt120 pt99 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw43,pw19,pw111] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_100111000011 : RayRectangle := box_10011100001.half true true

private theorem check_100111000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111000011) (main:=2) ![(137767/1048576:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (94519/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_split box_10011100001 true check_100111000010 check_100111000011

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_split box_1001110000 false check_10011100000 check_10011100001

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001110001) (main:=2) ![(20383/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111001) (main:=2) ![(14263/131072:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011101) (main:=2) ![(109149/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001111) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw527 := cornerPower qLo qHi (3528771/4194304:ℚ) (7604489664516,7604489664533) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (2480195/4194304:ℚ) (4348631870025,4348631870053) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (2762685/4194304:ℚ) (5159422245482,5159422245508) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (4577347/4194304:ℚ) (11485649502084,11485649502098) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw7,pw92,![pw527,pw528,pw529,pw530]⟩

private def pw531 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw92,pw0,![pw531,pw531,pw532,pw533]⟩

private def pw534 := cornerPower qLo qHi (32388641/33554432:ℚ) (9454955039862,9454955039869) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (24000033/33554432:ℚ) (5879327382747,5879327382771) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (26331615/33554432:ℚ) (6810001404720,6810001404741) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw534,pw535,pw536,pw534]⟩

private def shift_101000 : Fin 3 → ℚ := ![(207271/524288:ℚ), (-963497/4194304:ℚ), (-18609409/16777216:ℚ)]

private def mixed_101000 : ℚ := (540779/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt122 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw101,pw69,pw70] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def box_10100100 : RayRectangle := box_1010010.half true false

private def pw537 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (3760277/4194304:ℚ) (8410257130859,8410257130872) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (2187413/4194304:ℚ) (3563567205925,3563567205952) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (2531179/4194304:ℚ) (4491164962749,4491164962776) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (4284565/4194304:ℚ) (10343222821024,10343222821029) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw7,pw537,![pw538,pw539,pw540,pw541]⟩

private def pw542 := cornerPower qLo qHi (7582715/8388608:ℚ) (8520701573759,8520701573771) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (5485563/8388608:ℚ) (5100632559572,5100632559598) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (6048773/8388608:ℚ) (5955242939756,5955242939780) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (8631291/8388608:ℚ) (10462395216550,10462395216556) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw537,pw92,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower qLo qHi (32134323/33554432:ℚ) (9337556362692,9337556362699) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (19551411/33554432:ℚ) (4248273955658,4248273955686) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (22391629/33554432:ℚ) (5267188093467,5267188093492) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw537,pw537,![pw546,pw547,pw548,pw546]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw115.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100100 : Fin 3 → ℚ := ![(143985/1048576:ℚ), (12691/524288:ℚ), (-59877/65536:ℚ)]

private def mixed_10100100 : ℚ := (48585/262144:ℚ)

private def form_10100100 : CornerBilinear := cornerBilinearOf 2 shift_10100100 mixed_10100100

private theorem check_10100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100100) (cross:=mixed_10100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100100) (ps:=profiles) box_10100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw17,pw100,pw273] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_10100101 : RayRectangle := box_1010010.half true true

private def box_101001010 : RayRectangle := box_10100101.half false false

private def pw549 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (31108077/33554432:ℚ) (8869346494807,8869346494817) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (18525165/33554432:ℚ) (3900308869776,3900308869804) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (21320723/33554432:ℚ) (4873543679529,4873543679556) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (33205229/33554432:ℚ) (9835554801318,9835554801322) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw549,pw537,![pw550,pw551,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (4117597/4194304:ℚ) (9711690563175,9711690563180) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2020445/4194304:ℚ) (3142168664476,3142168664504) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (2436003/4194304:ℚ) (4226464671983,4226464672010) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (3855453/4194304:ℚ) (8750139019929,8750139019940) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw549,pw7,![pw554,pw555,pw556,pw557]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001010 : Fin 3 → ℚ := ![(43565/1048576:ℚ), (226923/2097152:ℚ), (-14449257/16777216:ℚ)]

private def mixed_101001010 : ℚ := (2085/65536:ℚ)

private def form_101001010 : CornerBilinear := cornerBilinearOf 2 shift_101001010 mixed_101001010

private theorem check_101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001010) (cross:=mixed_101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001010) (ps:=profiles) box_101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt55 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw124,pw17,pw103] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_101001011 : RayRectangle := box_10100101.half false true

private def box_1010010110 : RayRectangle := box_101001011.half true false

private def pw558 := cornerPower qLo qHi (1000653/1048576:ℚ) (9285370759833,9285370759841) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (541901/1048576:ℚ) (3512554022663,3512554022691) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (637747/1048576:ℚ) (4547000354400,4547000354427) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw549,pw549,![pw558,pw559,pw560,pw558]⟩

private def pw561 := cornerPower qLo qHi (16522719/16777216:ℚ) (9760642767668,9760642767673) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (9182687/16777216:ℚ) (3847121333829,3847121333856) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (10740257/16777216:ℚ) (4931561873776,4931561873802) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (15474143/16777216:ℚ) (8797246317077,8797246317088) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw537,pw549,![pw561,pw562,pw563,pw564]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw124.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap73Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw124.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw565 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1010010110 : Fin 3 → ℚ := ![(19685/524288:ℚ), (120421/1048576:ℚ), (-14376197/16777216:ℚ)]

private def mixed_1010010110 : ℚ := (213/8192:ℚ)

private def form_1010010110 : CornerBilinear := cornerBilinearOf 2 shift_1010010110 mixed_1010010110

private theorem check_1010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010110) (cross:=mixed_1010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010110) (ps:=profiles) box_1010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw565,pw18,pw82] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_1010010111 : RayRectangle := box_101001011.half true true

private def box_10100101110 : RayRectangle := box_1010010111.half false false

private def pw566 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (16266551/16777216:ℚ) (9521882167340,9521882167346) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (8926519/16777216:ℚ) (3678412443636,3678412443664) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (10472137/16777216:ℚ) (4737864270831,4737864270857) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (15742263/16777216:ℚ) (9040062985657,9040062985666) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw566,pw549,![pw567,pw568,pw569,pw570]⟩

private def pw571 := cornerPower qLo qHi (33451917/33554432:ℚ) (9951619750984,9951619750988) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (16674701/33554432:ℚ) (3301108717669,3301108717697) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (20025459/33554432:ℚ) (4412686332651,4412686332678) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (30306189/33554432:ℚ) (8509719280627,8509719280639) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw566,pw7,![pw571,pw572,pw573,pw574]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw124.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100101110 : Fin 3 → ℚ := ![(21667/524288:ℚ), (54763/524288:ℚ), (-7237711/8388608:ℚ)]

private def mixed_10100101110 : ℚ := (1065/32768:ℚ)

private def form_10100101110 : CornerBilinear := cornerBilinearOf 2 shift_10100101110 mixed_10100101110

private theorem check_10100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100101110) (cross:=mixed_10100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100101110) (ps:=profiles) box_10100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt129 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw124,pw115,pw129] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_10100101111 : RayRectangle := box_1010010111.half false true

private def box_101001011110 : RayRectangle := box_10100101111.half true false

private def pw575 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (32991627/33554432:ℚ) (9735463098448,9735463098453) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (17262987/33554432:ℚ) (3487594754603,3487594754630) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (20485749/33554432:ℚ) (4574521106482,4574521106509) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (30894475/33554432:ℚ) (8773014876411,8773014876421) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw566,pw575,![pw576,pw577,pw578,pw579]⟩

private def pw580 := cornerPower qLo qHi (33503479/33554432:ℚ) (9975942755101,9975942755104) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (17774839/33554432:ℚ) (3652908260987,3652908261015) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (21022473/33554432:ℚ) (4765932256998,4765932257025) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (30357751/33554432:ℚ) (8532678052930,8532678052942) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw537,pw575,![pw580,pw581,pw582,pw583]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (19/32:ℚ) (5/8:ℚ) pw565.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((19/32:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw565 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw32.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001011110 : Fin 3 → ℚ := ![(2583/65536:ℚ), (56567/524288:ℚ), (-451265/524288:ℚ)]

private def mixed_101001011110 : ℚ := (121/4096:ℚ)

private def form_101001011110 : CornerBilinear := cornerBilinearOf 2 shift_101001011110 mixed_101001011110

private theorem check_101001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001011110) (cross:=mixed_101001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001011110) (ps:=profiles) box_101001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt134 pt131 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw124,pw17,pw129] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_101001011111 : RayRectangle := box_10100101111.half true true

private theorem check_101001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001011111) (main:=2) ![(455371/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (192587/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101111 :=
  adaptiveCornerCheck_split box_10100101111 true check_101001011110 check_101001011111

private theorem check_1010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010111 :=
  adaptiveCornerCheck_split box_1010010111 false check_10100101110 check_10100101111

private theorem check_101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011 :=
  adaptiveCornerCheck_split box_101001011 true check_1010010110 check_1010010111

private theorem check_10100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101 :=
  adaptiveCornerCheck_split box_10100101 false check_101001010 check_101001011

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_split box_1010010 true check_10100100 check_10100101

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def box_101001100 : RayRectangle := box_10100110.half false false

private def pw584 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (31359689/33554432:ℚ) (8983317359430,8983317359440) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (22971081/33554432:ℚ) (5484855174172,5484855174197) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (25263415/33554432:ℚ) (6377360287588,6377360287610) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (33456841/33554432:ℚ) (9953941570702,9953941570706) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw584,pw92,![pw585,pw586,pw587,pw588]⟩

private def pw589 := cornerPower qLo qHi (33160909/33554432:ℚ) (9814755846079,9814755846083) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (20577997/33554432:ℚ) (4607213069293,4607213069320) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (23462195/33554432:ℚ) (5671873587441,5671873587466) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (31063757/33554432:ℚ) (8849326859803,8849326859814) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw584,pw537,![pw589,pw590,pw591,pw592]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw115.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(33205/1048576:ℚ), (271259/2097152:ℚ), (-1777589/2097152:ℚ)]

private def mixed_101001100 : ℚ := (2243/131072:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt127 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw18,pw116,pw103] (by decide +kernel) (gx:=gap78Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw593 := cornerPower qLo qHi (32257403/33554432:ℚ) (9394305145539,9394305145546) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (21771643/33554432:ℚ) (5037917198528,5037917198554) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (24365701/33554432:ℚ) (6021936980479,6021936980503) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw584,pw584,![pw593,pw594,pw595,pw593]⟩

private def pw596 := cornerPower qLo qHi (33285445/33554432:ℚ) (9873240712748,9873240712752) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (22799685/33554432:ℚ) (5420132922265,5420132922290) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (25434811/33554432:ℚ) (6446071669103,6446071669125) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (31188293/33554432:ℚ) (8905623026126,8905623026136) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw92,pw584,![pw596,pw597,pw598,pw599]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap80Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw18.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010 : Fin 3 → ℚ := ![(1909/65536:ℚ), (35213/262144:ℚ), (-14156689/16777216:ℚ)]

private def mixed_1010011010 : ℚ := (455/32768:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt138 pt124 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw31,pw44,pw82] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def box_101001101100 : RayRectangle := box_10100110110.half true false

private def pw600 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (32708417/33554432:ℚ) (9603337374414,9603337374419) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (21174081/33554432:ℚ) (4820523043383,4820523043409) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (23914687/33554432:ℚ) (5846224500703,5846224500727) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (31659841/33554432:ℚ) (9119976190374,9119976190382) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw584,pw600,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (32771401/33554432:ℚ) (9632663612392,9632663612397) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (22285641/33554432:ℚ) (5227727213367,5227727213392) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (24900279/33554432:ℚ) (6232681835601,6232681835624) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (31722825/33554432:ℚ) (9148749297408,9148749297417) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw605,pw584,![pw606,pw607,pw608,pw609]⟩

private def pw610 := cornerPower qLo qHi (33222135/33554432:ℚ) (9843492907460,9843492907464) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (21687799/33554432:ℚ) (5007201450868,5007201450894) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (24449545/33554432:ℚ) (6054813432561,6054813432584) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (31124983/33554432:ℚ) (8876987444385,8876987444395) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw605,pw600,![pw610,pw611,pw612,pw613]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw18.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw17.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101100 : Fin 3 → ℚ := ![(8225/262144:ℚ), (33557/262144:ℚ), (-14230059/16777216:ℚ)]

private def mixed_101001101100 : ℚ := (35/2048:ℚ)

private def form_101001101100 : CornerBilinear := cornerBilinearOf 2 shift_101001101100 mixed_101001101100

private theorem check_101001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101100) (cross:=mixed_101001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101100) (ps:=profiles) box_101001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw18,pw100,pw129] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_101001101101 : RayRectangle := box_10100110110.half true true

private theorem check_101001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001101101) (main:=2) ![(575753/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(310803/524288:ℚ), (134555/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_split box_10100110110 true check_101001101100 check_101001101101

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private theorem check_10100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100110111) (main:=2) ![(618193/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def box_10100111000 : RayRectangle := box_1010011100.half false false

private def box_101001110000 : RayRectangle := box_10100111000.half true false

private def pw614 := cornerPower qLo qHi (32589067/33554432:ℚ) (9547856908696,9547856908702) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (18957579/33554432:ℚ) (4045587291883,4045587291910) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (21936885/33554432:ℚ) (5098655306060,5098655306086) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (31540491/33554432:ℚ) (9065545100633,9065545100642) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw537,pw566,![pw614,pw615,pw616,pw617]⟩

private def pw618 := cornerPower qLo qHi (4080947/4194304:ℚ) (9575040296240,9575040296245) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (2508083/4194304:ℚ) (4426386616647,4426386616674) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (2865869/4194304:ℚ) (5468164162695,5468164162720) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (3949875/4194304:ℚ) (9092213849942,9092213849951) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw600,pw537,![pw618,pw619,pw620,pw621]⟩

private def pw622 := cornerPower qLo qHi (16550971/16777216:ℚ) (9787108394211,9787108394215) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (9735227/16777216:ℚ) (4220426775824,4220426775851) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (11236293/16777216:ℚ) (5297403282498,5297403282524) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (15502395/16777216:ℚ) (8822716972921,8822716972931) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw600,pw566,![pw622,pw623,pw624,pw625]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw115.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap84Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw565.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw565 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110000 : Fin 3 → ℚ := ![(18595/524288:ℚ), (1937/16384:ℚ), (-14338127/16777216:ℚ)]

private def mixed_101001110000 : ℚ := (189/8192:ℚ)

private def form_101001110000 : CornerBilinear := cornerBilinearOf 2 shift_101001110000 mixed_101001110000

private theorem check_101001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110000) (cross:=mixed_101001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110000) (ps:=profiles) box_101001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw115,pw18,pw129] (by decide +kernel) (gx:=gap83Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_101001110001 : RayRectangle := box_10100111000.half true true

private def box_1010011100010 : RayRectangle := box_101001110001.half false false

private def pw626 := cornerPower qLo qHi (41/64:ℚ) (4937128221282,4937128221309) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (8211373/8388608:ℚ) (9667203651789,9667203651794) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (4803501/8388608:ℚ) (4132661518491,4132661518519) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (5551187/8388608:ℚ) (5197683322715,5197683322741) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (7818157/8388608:ℚ) (8943821213653,8943821213663) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw626,pw566,![pw627,pw628,pw629,pw630]⟩

private def pw631 := cornerPower qLo qHi (33301651/33554432:ℚ) (9880860836428,9880860836431) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (18621587/33554432:ℚ) (3932533816651,3932533816679) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (21748589/33554432:ℚ) (5029464593884,5029464593911) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (30680211/33554432:ℚ) (8676775333104,8676775333116) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw626,pw549,![pw631,pw632,pw633,pw634]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (41/64:ℚ) pw115.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((41/64:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap86Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw124.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100010 : Fin 3 → ℚ := ![(9747/262144:ℚ), (59437/524288:ℚ), (-3596755/4194304:ℚ)]

private def mixed_1010011100010 : ℚ := (53/2048:ℚ)

private def form_1010011100010 : CornerBilinear := cornerBilinearOf 2 shift_1010011100010 mixed_1010011100010

private theorem check_1010011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100010) (cross:=mixed_1010011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100010) (ps:=profiles) box_1010011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt131 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw565,pw18,pw129] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_1010011100011 : RayRectangle := box_101001110001.half false true

private theorem check_1010011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011100011) (main:=2) ![(8035/16384:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(134555/262144:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110001 :=
  adaptiveCornerCheck_split box_101001110001 false check_1010011100010 check_1010011100011

private theorem check_10100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111000 :=
  adaptiveCornerCheck_split box_10100111000 true check_101001110000 check_101001110001

private def box_10100111001 : RayRectangle := box_1010011100.half false true

private def box_101001110010 : RayRectangle := box_10100111001.half true false

private theorem check_101001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110010 :=
  adaptiveCornerCheck_omitted (r:=box_101001110010) (main:=2) ![⟨(5324253436601,5324253436627),
    (7816141442623,7816141442661),
    (8031758343689,8031758343724)⟩,⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101001110011 : RayRectangle := box_10100111001.half true true

private theorem check_101001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001110011) (main:=2) ![(267227/524288:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111001 :=
  adaptiveCornerCheck_split box_10100111001 true check_101001110010 check_101001110011

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_split box_1010011100 false check_10100111000 check_10100111001

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011101) (main:=2) ![(494319/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001111) (main:=2) ![(575753/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw635 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (30610877/33554432:ℚ) (8645717009203,8645717009214) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (26416573/33554432:ℚ) (6844859402335,6844859402355) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (28109379/33554432:ℚ) (7552983545178,7552983545195) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (34805181/33554432:ℚ) (10597206614943,10597206614950) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw92,pw635,![pw636,pw637,pw638,pw639]⟩

private def pw640 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw635,pw0,![pw640,pw640,pw641,pw642]⟩

private def pw643 := cornerPower qLo qHi (32671163/33554432:ℚ) (9586006924423,9586006924429) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (28476859/33554432:ℚ) (7710082914215,7710082914232) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (30243397/33554432:ℚ) (8481791020733,8481791020746) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw635,pw635,![pw643,pw644,pw645,pw643]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw100.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap88Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw101.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(41451/2097152:ℚ), (167761/1048576:ℚ), (-13803355/16777216:ℚ)]

private def mixed_10101000 : ℚ := (655/262144:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt148 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw111,pw129,pw83] (by decide +kernel) (gx:=gap87Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw646 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (31641009/33554432:ℚ) (9111379627515,9111379627524) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (27446705/33554432:ℚ) (7272716925923,7272716925942) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (29176399/33554432:ℚ) (8012424063380,8012424063395) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (33738161/33554432:ℚ) (10086924309744,10086924309748) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw646,pw635,![pw647,pw648,pw649,pw650]⟩

private def pw651 := cornerPower qLo qHi (16708851/16777216:ℚ) (9935491831736,9935491831739) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (12514547/16777216:ℚ) (6283863255282,6283863255305) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (13699853/16777216:ℚ) (7252988317102,7252988317121) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (15660275/16777216:ℚ) (8965553590196,8965553590206) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw646,pw92,![pw651,pw652,pw653,pw654]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw100.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap90Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw100.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010010 : Fin 3 → ℚ := ![(25941/1048576:ℚ), (38317/262144:ℚ), (-14006389/16777216:ℚ)]

private def mixed_101010010 : ℚ := (1071/131072:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt124 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw55,pw101,pw137] (by decide +kernel) (gx:=gap89Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def box_10101001100 : RayRectangle := box_1010100110.half false false

private def pw655 := cornerPower qLo qHi (16263435/16777216:ℚ) (9518991358125,9518991358131) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (13117707/16777216:ℚ) (6770609794971,6770609794992) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (14145269/16777216:ℚ) (7630280668658,7630280668675) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw646,pw646,![pw655,pw656,pw657,pw655]⟩

private def pw658 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (32156083/33554432:ℚ) (9347580060430,9347580060437) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (27961779/33554432:ℚ) (7490220406990,7490220407008) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (29709901/33554432:ℚ) (8245876252239,8245876252252) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (33204659/33554432:ℚ) (9835287202587,9835287202591) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw658,pw635,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower qLo qHi (33041737/33554432:ℚ) (9758910197806,9758910197811) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (26750281/33554432:ℚ) (6982413188123,6982413188143) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (28824247/33554432:ℚ) (7859687519653,7859687519669) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (31993161/33554432:ℚ) (9272626844346,9272626844353) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw658,pw646,![pw663,pw664,pw665,pw666]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw44.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap92Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw44.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001100 : Fin 3 → ℚ := ![(757/32768:ℚ), (157333/1048576:ℚ), (-13949271/16777216:ℚ)]

private def mixed_10101001100 : ℚ := (207/32768:ℚ)

private def form_10101001100 : CornerBilinear := cornerBilinearOf 2 shift_10101001100 mixed_10101001100

private theorem check_10101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001100) (cross:=mixed_10101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001100) (ps:=profiles) box_10101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw55,pw69,pw103] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_10101001101 : RayRectangle := box_1010100110.half false true

private def box_101010011010 : RayRectangle := box_10101001101.half true false

private def pw667 := cornerPower qLo qHi (16299155/16777216:ℚ) (9552149326058,9552149326064) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (13677715/16777216:ℚ) (7234420831720,7234420831739) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (14633837/16777216:ℚ) (8052188981605,8052188981620) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw658,pw658,![pw667,pw668,pw669,pw667]⟩

private def pw670 := cornerPower qLo qHi (8278325/8388608:ℚ) (9792431503231,9792431503235) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (6967605/8388608:ℚ) (7451469245782,7451469245800) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (7450315/8388608:ℚ) (8286101265494,8286101265507) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (8016181/8388608:ℚ) (9305522391044,9305522391051) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw635,pw658,![pw670,pw671,pw672,pw673]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw55.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap94Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw55.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011010 : Fin 3 → ℚ := ![(733/32768:ℚ), (79631/524288:ℚ), (-13922103/16777216:ℚ)]

private def mixed_101010011010 : ℚ := (45/8192:ℚ)

private def form_101010011010 : CornerBilinear := cornerBilinearOf 2 shift_101010011010 mixed_101010011010

private theorem check_101010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011010) (cross:=mixed_101010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011010) (ps:=profiles) box_101010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt150 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw101,pw69,pw82] (by decide +kernel) (gx:=gap93Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_101010011011 : RayRectangle := box_10101001101.half true true

private def box_1010100110110 : RayRectangle := box_101010011011.half false false

private def pw674 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (8213951/8388608:ℚ) (9672014557750,9672014557755) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (6903231/8388608:ℚ) (7342648622261,7342648622279) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (7383617/8388608:ℚ) (8168836554069,8168836554083) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (8082879/8388608:ℚ) (9428537778111,9428537778117) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw674,pw658,![pw675,pw676,pw677,pw678]⟩

private def pw679 := cornerPower qLo qHi (4162397/4194304:ℚ) (9879696941510,9879696941514) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (3375965/4194304:ℚ) (7089217708763,7089217708783) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (3636387/4194304:ℚ) (7975326631393,7975326631408) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (3965789/4194304:ℚ) (9150343247695,9150343247704) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw674,pw646,![pw679,pw680,pw681,pw682]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw55.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap96Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw44.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110110 : Fin 3 → ℚ := ![(6135/262144:ℚ), (77891/524288:ℚ), (-13969137/16777216:ℚ)]

private def mixed_1010100110110 : ℚ := (55/8192:ℚ)

private def form_1010100110110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110110 mixed_1010100110110

private theorem check_1010100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110110) (cross:=mixed_1010100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110110) (ps:=profiles) box_1010100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt155 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw55,pw69,pw82] (by decide +kernel) (gx:=gap95Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private def box_1010100110111 : RayRectangle := box_101010011011.half false true

private def box_10101001101110 : RayRectangle := box_1010100110111.half true false

private def pw683 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (8269335/8388608:ℚ) (9775581935348,9775581935353) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (6827543/8388608:ℚ) (7215459697134,7215459697153) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (7328233/8388608:ℚ) (8071933040373,8071933040388) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (8007191/8388608:ℚ) (9288987191984,9288987191991) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw674,pw683,![pw684,pw685,pw686,pw687]⟩

private def pw688 := cornerPower qLo qHi (16667405/16777216:ℚ) (9896459086434,9896459086438) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (13783821/16777216:ℚ) (7323573095489,7323573095507) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (14789875/16777216:ℚ) (8188696145601,8188696145615) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (15880973/16777216:ℚ) (9166637858231,9166637858239) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw635,pw683,![pw688,pw689,pw690,pw691]⟩

private def pw692 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap97Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (7/8:ℚ) pw692.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw692 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw693 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def gap98Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-53/64:ℚ) pw693.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-53/64:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw693 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001101110 : Fin 3 → ℚ := ![(1513/65536:ℚ), (19589/131072:ℚ), (-1744559/2097152:ℚ)]

private def mixed_10101001101110 : ℚ := (13/2048:ℚ)

private def form_10101001101110 : CornerBilinear := cornerBilinearOf 2 shift_10101001101110 mixed_10101001101110

private theorem check_10101001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001101110) (cross:=mixed_10101001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001101110) (ps:=profiles) box_10101001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt160 pt157 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw55,pw69,pw129] (by decide +kernel) (gx:=gap97Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private def box_10101001101111 : RayRectangle := box_1010100110111.half true true

private theorem check_10101001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101001101111) (main:=2) ![(205699/262144:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (777891/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110111 :=
  adaptiveCornerCheck_split box_1010100110111 true check_10101001101110 check_10101001101111

private theorem check_101010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011011 :=
  adaptiveCornerCheck_split box_101010011011 false check_1010100110110 check_1010100110111

private theorem check_10101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001101 :=
  adaptiveCornerCheck_split box_10101001101 true check_101010011010 check_101010011011

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_split box_1010100110 false check_10101001100 check_10101001101

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def box_101010011100 : RayRectangle := box_10101001110.half true false

private def pw694 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (32971655/33554432:ℚ) (9726123751234,9726123751239) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (25631623/33554432:ℚ) (6525306824632,6525306824654) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (27845753/33554432:ℚ) (7441019125870,7441019125887) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (31923079/33554432:ℚ) (9240453760646,9240453760654) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw646,pw694,![pw695,pw696,pw697,pw698]⟩

private def pw699 := cornerPower qLo qHi (2092899/2097152:ℚ) (9967876214646,9967876214649) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (1634147/2097152:ℚ) (6734216642817,6734216642838) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (1773725/2097152:ℚ) (7668388151915,7668388151932) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (1961827/2097152:ℚ) (8996734445751,8996734445761) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw658,pw694,![pw699,pw700,pw701,pw702]⟩

private def gap99Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw116.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011100 : Fin 3 → ℚ := ![(13009/524288:ℚ), (75915/524288:ℚ), (-7010405/8388608:ℚ)]

private def mixed_101010011100 : ℚ := (69/8192:ℚ)

private def form_101010011100 : CornerBilinear := cornerBilinearOf 2 shift_101010011100 mixed_101010011100

private theorem check_101010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011100) (cross:=mixed_101010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011100) (ps:=profiles) box_101010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt162 pt155 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw44,pw101,pw82] (by decide +kernel) (gx:=gap91Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_101010011101 : RayRectangle := box_10101001110.half true true

private theorem check_101010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010011101) (main:=2) ![(188043/262144:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001110 :=
  adaptiveCornerCheck_split box_10101001110 true check_101010011100 check_101010011101

private def box_10101001111 : RayRectangle := box_1010100111.half false true

private theorem check_10101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101001111) (main:=2) ![(798991/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111 :=
  adaptiveCornerCheck_split box_1010100111 false check_10101001110 check_10101001111

private theorem check_101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011 :=
  adaptiveCornerCheck_split box_101010011 true check_1010100110 check_1010100111

private theorem check_10101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001 :=
  adaptiveCornerCheck_split box_10101001 false check_101010010 check_101010011

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def box_1010101000 : RayRectangle := box_101010100.half true false

private def pw703 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (993449/1048576:ℚ) (9179642255694,9179642255702) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (927913/1048576:ℚ) (8238537715654,8238537715668) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (972631/1048576:ℚ) (8876629884548,8876629884558) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (1058985/1048576:ℚ) (10157792177910,10157792177914) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw635,pw703,![pw704,pw705,pw706,pw707]⟩

private def pw708 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw703,pw0,![pw708,pw708,pw709,pw710]⟩

private def pw711 := cornerPower qLo qHi (16410383/16777216:ℚ) (9655671713508,9655671713513) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (15361807/16777216:ℚ) (8696238718249,8696238718260) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (16095473/16777216:ℚ) (9363647899500,9363647899507) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw703,pw703,![pw711,pw712,pw713,pw711]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw101.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap101Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw111.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101000 : Fin 3 → ℚ := ![(9629/524288:ℚ), (85659/524288:ℚ), (-6873225/8388608:ℚ)]

private def mixed_1010101000 : ℚ := (9/8192:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw129,pw82,pw137] (by decide +kernel) (gx:=gap100Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def pw714 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (16152783/16777216:ℚ) (9416546301751,9416546301758) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (15104207/16777216:ℚ) (8466246187716,8466246187729) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (15828785/16777216:ℚ) (9118939349787,9118939349796) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (16677071/16777216:ℚ) (9905557198465,9905557198469) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw714,pw703,![pw715,pw716,pw717,pw718]⟩

private def pw719 := cornerPower qLo qHi (4148281/4194304:ℚ) (9826645208799,9826645208804) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (3623993/4194304:ℚ) (7932286309669,7932286309684) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (3847111/4194304:ℚ) (8720150591327,8720150591338) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (4017209/4194304:ℚ) (9339098813983,9339098813990) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw714,pw635,![pw719,pw720,pw721,pw722]⟩

private def gap102Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw101.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap103Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw101.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010010 : Fin 3 → ℚ := ![(10785/524288:ℚ), (164617/1048576:ℚ), (-13846993/16777216:ℚ)]

private def mixed_10101010010 : ℚ := (113/32768:ℚ)

private def form_10101010010 : CornerBilinear := cornerBilinearOf 2 shift_10101010010 mixed_10101010010

private theorem check_10101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010010) (cross:=mixed_10101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010010) (ps:=profiles) box_10101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt150 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw69,pw129,pw103] (by decide +kernel) (gx:=gap102Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def pw723 := cornerPower qLo qHi (16372671/16777216:ℚ) (9620526172416,9620526172421) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (14799807/16777216:ℚ) (8197413631227,8197413631241) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (15608897/16777216:ℚ) (8918978169347,8918978169357) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw714,pw714,![pw723,pw724,pw725,pw723]⟩

private def pw726 := cornerPower qLo qHi (33260497/33554432:ℚ) (9861514308583,9861514308587) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (30114769/33554432:ℚ) (8424686484318,8424686484331) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (31751215/33554432:ℚ) (9161729692285,9161729692294) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (32211921/33554432:ℚ) (9373319871853,9373319871861) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw703,pw714,![pw726,pw727,pw728,pw729]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw69.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap105Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw69.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100110 : Fin 3 → ℚ := ![(5219/262144:ℚ), (83207/524288:ℚ), (-3454995/4194304:ℚ)]

private def mixed_101010100110 : ℚ := (45/16384:ℚ)

private def form_101010100110 : CornerBilinear := cornerBilinearOf 2 shift_101010100110 mixed_101010100110

private theorem check_101010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100110) (cross:=mixed_101010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100110) (ps:=profiles) box_101010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt169 pt166 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw111,pw129,pw82] (by decide +kernel) (gx:=gap104Cap) (gy:=gap105Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) hp (by decide +kernel) hx hy)

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def box_1010101001110 : RayRectangle := box_101010100111.half false false

private def pw730 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (33002919/33554432:ℚ) (9740744950281,9740744950286) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (29857191/33554432:ℚ) (8310763104330,8310763104343) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (31484505/33554432:ℚ) (9040053428857,9040053428866) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (32478631/33554432:ℚ) (9496625916131,9496625916138) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw730,pw714,![pw731,pw732,pw733,pw734]⟩

private def pw735 := cornerPower qLo qHi (33443793/33554432:ℚ) (9947789468375,9947789468378) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (29249489/33554432:ℚ) (8044260699236,8044260699250) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (31043631/33554432:ℚ) (8840241326939,8840241326949) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (31870929/33554432:ℚ) (9216539650421,9216539650429) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw730,pw635,![pw735,pw736,pw737,pw738]⟩

private def gap106Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw69.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap107Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw101.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001110 : Fin 3 → ℚ := ![(5495/262144:ℚ), (40763/262144:ℚ), (-6934379/8388608:ℚ)]

private def mixed_1010101001110 : ℚ := (1/256:ℚ)

private def form_1010101001110 : CornerBilinear := cornerBilinearOf 2 shift_1010101001110 mixed_1010101001110

private theorem check_1010101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001110) (cross:=mixed_1010101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001110) (ps:=profiles) box_1010101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt168 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw69,pw129,pw82] (by decide +kernel) (gx:=gap106Cap) (gy:=gap107Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) hp (by decide +kernel) hx hy)

private def box_1010101001111 : RayRectangle := box_101010100111.half false true

private theorem check_1010101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101001111) (main:=2) ![(28769/32768:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (448621/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100111 :=
  adaptiveCornerCheck_split box_101010100111 false check_1010101001110 check_1010101001111

private theorem check_10101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011 :=
  adaptiveCornerCheck_split box_10101010011 true check_101010100110 check_101010100111

private theorem check_1010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001 :=
  adaptiveCornerCheck_split box_1010101001 false check_10101010010 check_10101010011

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw739 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw739,pw0,![pw740,pw740,pw741,pw742]⟩

private def pw743 := cornerPower qLo qHi (33335967/33554432:ℚ) (9897003512122,9897003512126) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (31238815/33554432:ℚ) (8928498910783,8928498910793) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (32724321/33554432:ℚ) (9610739386221,9610739386227) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (32287391/33554432:ℚ) (9408151001581,9408151001588) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw739,pw703,![pw743,pw744,pw745,pw746]⟩

private def gap108Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw111.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2403/131072:ℚ), (42837/262144:ℚ), (-3436485/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (35/32768:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt166 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw129,pw103,pw103] (by decide +kernel) (gx:=gap108Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw747 := cornerPower qLo qHi (32897361/33554432:ℚ) (9691411292502,9691411292507) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (31848785/33554432:ℚ) (9206392129300,9206392129308) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (33162927/33554432:ℚ) (9815702521185,9815702521189) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw739,pw739,![pw747,pw748,pw749,pw747]⟩

private def pw750 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw750,pw750,pw751,pw750]⟩

private def pw752 := cornerPower qLo qHi (8353147/8388608:ℚ) (9933082075768,9933082075772) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (8091003/8388608:ℚ) (9443562097489,9443562097496) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (8424069/8388608:ℚ) (10067083604025,10067083604029) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw0,pw739,![pw752,pw753,pw754,pw753]⟩

private def gap109Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw129.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap110Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw129.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9309/524288:ℚ), (86503/524288:ℚ), (-13719443/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (1/2048:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt175 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw82,pw103,pw82] (by decide +kernel) (gx:=gap109Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def box_10101010101100 : RayRectangle := box_1010101010110.half true false

private def pw755 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (33116529/33554432:ℚ) (9793945020921,9793945020925) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (31543665/33554432:ℚ) (9066991086903,9066991086912) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (32943759/33554432:ℚ) (9713084505349,9713084505354) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (32592241/33554432:ℚ) (9549330823088,9549330823094) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw739,pw755,![pw756,pw757,pw758,pw759]⟩

private def pw760 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (16577487/16777216:ℚ) (9811971840807,9811971840812) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (16053199/16777216:ℚ) (9324698587046,9324698587054) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (16714801/16777216:ℚ) (9941100037892,9941100037895) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (16315343/16777216:ℚ) (9567190243297,9567190243302) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw760,pw739,![pw761,pw762,pw763,pw764]⟩

private def pw765 := cornerPower qLo qHi (33374137/33554432:ℚ) (9914970580205,9914970580209) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (31801273/33554432:ℚ) (9184633610367,9184633610376) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (33210439/33554432:ℚ) (9838000872139,9838000872143) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (32325561/33554432:ℚ) (9425785478954,9425785478961) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw760,pw755,![pw765,pw766,pw767,pw768]⟩

private def gap111Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw129.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw769 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap112Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw769.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw769 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010101100 : Fin 3 → ℚ := ![(4841/262144:ℚ), (21333/131072:ℚ), (-13755775/16777216:ℚ)]

private def mixed_10101010101100 : ℚ := (5/4096:ℚ)

private def form_10101010101100 : CornerBilinear := cornerBilinearOf 2 shift_10101010101100 mixed_10101010101100

private theorem check_10101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101100) (cross:=mixed_10101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101100) (ps:=profiles) box_10101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt175 pt178 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw129,pw82,pw82] (by decide +kernel) (gx:=gap111Cap) (gy:=gap112Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) hp (by decide +kernel) hx hy)

private def box_10101010101101 : RayRectangle := box_1010101010110.half true true

private theorem check_10101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010101101) (main:=2) ![(31145/32768:ℚ), (945701/1048576:ℚ), (1:ℚ)] ![(511377/524288:ℚ), (60739/65536:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_split box_1010101010110 true check_10101010101100 check_10101010101101

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private theorem check_1010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101010111) (main:=2) ![(255621/262144:ℚ), (945701/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (997169/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011 :=
  adaptiveCornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101 :=
  adaptiveCornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def box_101010101100 : RayRectangle := box_10101010110.half true false

private def box_1010101011000 : RayRectangle := box_101010101100.half false false

private def pw770 := cornerPower qLo qHi (16539183/16777216:ℚ) (9776062533764,9776062533769) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (15490607/16777216:ℚ) (8812086170203,8812086170214) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (16228817/16777216:ℚ) (9486896971723,9486896971729) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (16277039/16777216:ℚ) (9531614588135,9531614588141) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw755,pw703,![pw770,pw771,pw772,pw773]⟩

private def pw774 := cornerPower qLo qHi (33518075/33554432:ℚ) (9982832009458,9982832009461) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (30372347/33554432:ℚ) (8539181291339,8539181291351) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (32017925/33554432:ℚ) (9284005310383,9284005310391) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (31945211/33554432:ℚ) (9250609609415,9250609609423) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw755,pw714,![pw774,pw775,pw776,pw777]⟩

private def gap113Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw111.cert.values.hi

private theorem gap113 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011000 : Fin 3 → ℚ := ![(1301/65536:ℚ), (83237/524288:ℚ), (-1727385/2097152:ℚ)]

private def mixed_1010101011000 : ℚ := (11/4096:ℚ)

private def form_1010101011000 : CornerBilinear := cornerBilinearOf 2 shift_1010101011000 mixed_1010101011000

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011000) (cross:=mixed_1010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011000) (ps:=profiles) box_1010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt170 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw111,pw129,pw82] (by decide +kernel) (gx:=gap113Cap) (gy:=gap105Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) hp (by decide +kernel) hx hy)

private def box_1010101011001 : RayRectangle := box_101010101100.half false true

private theorem check_1010101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101011001) (main:=2) ![(971045/1048576:ℚ), (447885/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (29585/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101100 :=
  adaptiveCornerCheck_split box_101010101100 false check_1010101011000 check_1010101011001

private def box_101010101101 : RayRectangle := box_10101010110.half true true

private theorem check_101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010101101) (main:=2) ![(945701/1048576:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (448621/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_split box_10101010110 true check_101010101100 check_101010101101

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private theorem check_10101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010111) (main:=2) ![(31145/32768:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(1:ℚ), (29585/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def box_10101011000 : RayRectangle := box_1010101100.half false false

private def box_101010110000 : RayRectangle := box_10101011000.half true false

private def box_1010101100000 : RayRectangle := box_101010110000.half false false

private def pw778 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (32928705/33554432:ℚ) (9706050594393,9706050594398) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (28734401/33554432:ℚ) (7820893144460,7820893144476) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (30510143/33554432:ℚ) (8600666270481,8600666270493) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (32404417/33554432:ℚ) (9462255403508,9462255403515) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw778,pw635,![pw779,pw780,pw781,pw782]⟩

private def pw783 := cornerPower qLo qHi (16685399/16777216:ℚ) (9913398393616,9913398393620) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (14063959/16777216:ℚ) (7560880439809,7560880439826) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (15034025/16777216:ℚ) (8403980799657,8403980799670) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (15898967/16777216:ℚ) (9183105202007,9183105202016) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw778,pw658,![pw783,pw784,pw785,pw786]⟩

private def gap114Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw101.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100000 : Fin 3 → ℚ := ![(2917/131072:ℚ), (79687/524288:ℚ), (-13920423/16777216:ℚ)]

private def mixed_1010101100000 : ℚ := (11/2048:ℚ)

private def form_1010101100000 : CornerBilinear := cornerBilinearOf 2 shift_1010101100000 mixed_1010101100000

private theorem check_1010101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100000) (cross:=mixed_1010101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100000) (ps:=profiles) box_1010101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt157 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw101,pw111,pw82] (by decide +kernel) (gx:=gap114Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_1010101100001 : RayRectangle := box_101010110000.half false true

private theorem check_1010101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101100001) (main:=2) ![(871187/1048576:ℚ), (798991/1048576:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_split box_101010110000 false check_1010101100000 check_1010101100001

private def box_101010110001 : RayRectangle := box_10101011000.half true true

private theorem check_101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110001) (main:=2) ![(423431/524288:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000 :=
  adaptiveCornerCheck_split box_10101011000 true check_101010110000 check_101010110001

private def box_10101011001 : RayRectangle := box_1010101100.half false true

private theorem check_10101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101011001) (main:=2) ![(447885/524288:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_split box_1010101100 false check_10101011000 check_10101011001

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101101) (main:=2) ![(423431/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010111) (main:=2) ![(945701/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(1:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def box_101011000000 : RayRectangle := box_10101100000.half true false

private def pw787 := cornerPower qLo qHi (32836363/33554432:ℚ) (9662945393629,9662945393634) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (23399179/33554432:ℚ) (5647747533151,5647747533175) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (25883893/33554432:ℚ) (6627390458186,6627390458208) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (31787787/33554432:ℚ) (9178461046322,9178461046330) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw92,pw605,![pw787,pw788,pw789,pw790]⟩

private def pw791 := cornerPower qLo qHi (16451579/16777216:ℚ) (9694118182694,9694118182699) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (12257275/16777216:ℚ) (6080348276293,6080348276316) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (13432837/16777216:ℚ) (7030212640532,7030212640552) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (15927291/16777216:ℚ) (9209048214555,9209048214563) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw694,pw92,![pw791,pw792,pw793,pw794]⟩

private def pw795 := cornerPower qLo qHi (4168835/4194304:ℚ) (9903927669791,9903927669795) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (2989187/4194304:ℚ) (5845763039478,5845763039502) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (3302269/4194304:ℚ) (6845507882608,6845507882628) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (3906691/4194304:ℚ) (8935164889814,8935164889824) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw694,pw605,![pw795,pw796,pw797,pw798]⟩

private def gap115Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw100.cert.values.hi

private theorem gap115 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap116Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw31.cert.values.hi

private theorem gap116 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000000 : Fin 3 → ℚ := ![(14571/524288:ℚ), (35883/262144:ℚ), (-14123545/16777216:ℚ)]

private def mixed_101011000000 : ℚ := (25/2048:ℚ)

private def form_101011000000 : CornerBilinear := cornerBilinearOf 2 shift_101011000000 mixed_101011000000

private theorem check_101011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000000) (cross:=mixed_101011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000000) (ps:=profiles) box_101011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw100,pw44,pw129] (by decide +kernel) (gx:=gap115Cap) (gy:=gap116Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) hp (by decide +kernel) hx hy)

private def box_101011000001 : RayRectangle := box_10101100000.half true true

private theorem check_101011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011000001) (main:=2) ![(165439/262144:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(709335/1048576:ℚ), (310803/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100000 :=
  adaptiveCornerCheck_split box_10101100000 true check_101011000000 check_101011000001

private def box_10101100001 : RayRectangle := box_1010110000.half false true

private theorem check_10101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100001) (main:=2) ![(706421/1048576:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_split box_1010110000 false check_10101100000 check_10101100001

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110001) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001) (main:=2) ![(188043/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101101) (main:=2) ![(423431/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010111) (main:=2) ![(165439/262144:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def box_10110000000 : RayRectangle := box_1011000000.half false false

private def pw799 := cornerPower qLo qHi (32429827/33554432:ℚ) (9474018284243,9474018284250) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (15652611/33554432:ℚ) (2986200101671,2986200101698) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (18950397/33554432:ℚ) (4043158362061,4043158362089) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (31381251/33554432:ℚ) (8993109110158,8993109110167) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw575,pw7,![pw799,pw800,pw801,pw802]⟩

private def pw803 := cornerPower qLo qHi (16679283/16777216:ℚ) (9907639674892,9907639674895) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (7242099/16777216:ℚ) (2640692376502,2640692376529) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (9010829/16777216:ℚ) (3733629452428,3733629452456) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (15106419/16777216:ℚ) (8468211428100,8468211428113) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw575,pw461,![pw803,pw804,pw805,pw806]⟩

private def gap117Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000000 : Fin 3 → ℚ := ![(12477/262144:ℚ), (95595/1048576:ℚ), (-14593845/16777216:ℚ)]

private def mixed_10110000000 : ℚ := (713/16384:ℚ)

private def form_10110000000 : CornerBilinear := cornerBilinearOf 2 shift_10110000000 mixed_10110000000

private theorem check_10110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000000) (cross:=mixed_10110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000000) (ps:=profiles) box_10110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt109 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw233,pw565,pw129] (by decide +kernel) (gx:=gap117Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_10110000001 : RayRectangle := box_1011000000.half false true

private def box_101100000010 : RayRectangle := box_10110000001.half true false

private def pw807 := cornerPower qLo qHi (8223299/8388608:ℚ) (9689466631616,9689466631621) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (3766851/8388608:ℚ) (2811191151726,2811191151753) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (4621757/8388608:ℚ) (3887590226586,3887590226614) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (7699011/8388608:ℚ) (8728754625920,8728754625931) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw575,pw477,![pw807,pw808,pw809,pw810]⟩

private def pw811 := cornerPower qLo qHi (8350875/8388608:ℚ) (9928800272925,9928800272928) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (3894427/8388608:ℚ) (2963582755750,2963582755777) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (4756325/8388608:ℚ) (4068516779591,4068516779619) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (7564443/8388608:ℚ) (8488181658616,8488181658629) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw549,pw477,![pw811,pw812,pw813,pw814]⟩

private def gap118Cap : ℚ := cornerBlendUpper qHi (17/32:ℚ) (9/16:ℚ) pw32.cert.values.hi

private theorem gap118 : MomentBlendGap criticalQ ((17/32:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap119Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw233.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000010 : Fin 3 → ℚ := ![(23659/524288:ℚ), (24977/262144:ℚ), (-7277911/8388608:ℚ)]

private def mixed_101100000010 : ℚ := (645/16384:ℚ)

private def form_101100000010 : CornerBilinear := cornerBilinearOf 2 shift_101100000010 mixed_101100000010

private theorem check_101100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000010) (cross:=mixed_101100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000010) (ps:=profiles) box_101100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt190 pt129 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw16,pw565,pw111] (by decide +kernel) (gx:=gap118Cap) (gy:=gap119Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) hp (by decide +kernel) hx hy)

private def box_101100000011 : RayRectangle := box_10110000001.half true true

private theorem check_101100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100000011) (main:=2) ![(190567/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (157965/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000001 :=
  adaptiveCornerCheck_split box_10110000001 true check_101100000010 check_101100000011

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_split box_1011000000 false check_10110000000 check_10110000001

private def box_1011000001 : RayRectangle := box_101100000.half true true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000001) (main:=2) ![(345901/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100001) (main:=2) ![(208817/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110001) (main:=2) ![(494319/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011001) (main:=2) ![(345901/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101101) (main:=2) ![(165439/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(1:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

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

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def pw815 := cornerPower qLo qHi (16542881/16777216:ℚ) (9779527222436,9779527222440) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (496479/16777216:ℚ) (37746717851,37746717855) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (234335/16777216:ℚ) (11483662464,11483662467) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (16280737/16777216:ℚ) (9535047050817,9535047050823) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw3,pw164,![pw815,pw816,pw817,pw818]⟩

private def pw819 := cornerPower qLo qHi (16459593/16777216:ℚ) (9701603856871,9701603856876) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (317623/16777216:ℚ) (18595762860,18595762864) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (448695/16777216:ℚ) (32152936455,32152936460) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (16328521/16777216:ℚ) (9579440897179,9579440897184) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw177,pw3,![pw819,pw820,pw821,pw822]⟩

private def pw823 := cornerPower qLo qHi (8319199/8388608:ℚ) (9869174807646,9869174807650) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (200481/8388608:ℚ) (26902855011,26902855015) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (134945/8388608:ℚ) (14365385618,14365385622) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (8122591/8388608:ℚ) (9502063995737,9502063995743) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw177,pw164,![pw823,pw824,pw825,pw826]⟩

private def gap120Cap : ℚ := 4*(pw195.cert.values.hi)

private theorem gap120 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_uniform pw195 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000 : Fin 3 → ℚ := ![(-1121/32768:ℚ), (-9997/65536:ℚ), (-8003207/8388608:ℚ)]

private def mixed_110000000000000 : ℚ := (-27739/1024:ℚ)

private def form_110000000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000 mixed_110000000000000

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000) (cross:=mixed_110000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000) (ps:=profiles) box_110000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt192 pt193 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw82] (by decide +kernel) (gx:=gap120Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def pw827 := cornerPower qLo qHi (16535065/16777216:ℚ) (9772204876648,9772204876653) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (373223/16777216:ℚ) (24013245175,24013245179) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (16272921/16777216:ℚ) (9527792820620,9527792820626) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw177,pw177,![pw827,pw828,pw828,pw829]⟩

private def pw830 := cornerPower qLo qHi (33299569/33554432:ℚ) (9879881750536,9879881750539) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (517007/33554432:ℚ) (13416715503,13416715507) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (779151/33554432:ℚ) (25702063236,25702063240) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (32513137/33554432:ℚ) (9512622238087,9512622238094) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw164,pw177,![pw830,pw831,pw832,pw833]⟩

private def gap121Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw196.cert.values.hi

private theorem gap121 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000010 : Fin 3 → ℚ := ![(-315/32768:ℚ), (77235/131072:ℚ), (-8004819/8388608:ℚ)]

private def mixed_1100000000000010 : ℚ := (-97107/1024:ℚ)

private def form_1100000000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010 mixed_1100000000000010

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010) (cross:=mixed_1100000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010) (ps:=profiles) box_1100000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt193 pt195 pt67 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw82] (by decide +kernel) (gx:=gap121Cap) (gy:=gap120Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) hp (by decide +kernel) hx hy)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def pw834 := cornerPower qLo qHi (33422041/33554432:ℚ) (9937536570934,9937536570937) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (656679/33554432:ℚ) (19599960385,19599960389) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (32373465/33554432:ℚ) (9447934289583,9447934289589) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw164,pw164,![pw834,pw835,pw835,pw836]⟩

private def shift_1100000000000011 : Fin 3 → ℚ := ![(-182561/131072:ℚ), (-39947/32768:ℚ), (-15772615/16777216:ℚ)]

private def mixed_1100000000000011 : ℚ := (42097/512:ℚ)

private def form_1100000000000011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000011 mixed_1100000000000011

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000011) (cross:=mixed_1100000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000011) (ps:=profiles) box_1100000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt195 pt194 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw82] (by decide +kernel) (gx:=gap121Cap) (gy:=gap121Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) hp (by decide +kernel) hx hy)

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def pw837 := cornerPower qLo qHi (16735217/16777216:ℚ) (9960352132109,9960352132113) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (566287/16777216:ℚ) (46498308017,46498308022) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (173071/16777216:ℚ) (7103607831,7103607834) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (16079857/16777216:ℚ) (9349253059254,9349253059261) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw177,pw151,![pw837,pw838,pw839,pw840]⟩

private def shift_110000000000010 : Fin 3 → ℚ := ![(-75561/131072:ℚ), (52907/262144:ℚ), (-16099309/16777216:ℚ)]

private def mixed_110000000000010 : ℚ := (15599/2048:ℚ)

private def form_110000000000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000010 mixed_110000000000010

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000010) (cross:=mixed_110000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000010) (ps:=profiles) box_110000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt38 pt194 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw152,pw165,pw82] (by decide +kernel) (gx:=gap120Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def box_1100000000000110 : RayRectangle := box_110000000000011.half true false

private def box_11000000000001100 : RayRectangle := box_1100000000000110.half false false

private def pw841 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (16689257/16777216:ℚ) (9917031654192,9917031654196) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (481175/16777216:ℚ) (35919240625,35919240629) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (219031/16777216:ℚ) (10317891943,10317891947) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (16164969/16777216:ℚ) (9427808424617,9427808424624) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw177,pw841,![pw842,pw843,pw844,pw845]⟩

private def pw846 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (16675359/16777216:ℚ) (9903945555473,9903945555476) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (364001/16777216:ℚ) (23079634855,23079634859) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (298465/16777216:ℚ) (16849640421,16849640425) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (16216607/16777216:ℚ) (9475586612766,9475586612772) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw846,pw164,![pw847,pw848,pw849,pw850]⟩

private def pw851 := cornerPower qLo qHi (16728743/16777216:ℚ) (9954245723146,9954245723149) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (441689/16777216:ℚ) (31360861453,31360861457) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (245081/16777216:ℚ) (12329446394,12329446398) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (16138919/16777216:ℚ) (9403739438338,9403739438345) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw846,pw841,![pw851,pw852,pw853,pw854]⟩

private def pw855 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap122Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw196.cert.values.hi

private theorem gap122 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap123Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw178.cert.values.hi

private theorem gap123 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap123Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001100 : Fin 3 → ℚ := ![(857/32768:ℚ), (19727/65536:ℚ), (-4042125/4194304:ℚ)]

private def mixed_11000000000001100 : ℚ := (-2525/256:ℚ)

private def form_11000000000001100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001100 mixed_11000000000001100

private theorem check_11000000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001100) (cross:=mixed_11000000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001100) (ps:=profiles) box_11000000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt194 pt199 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw129] (by decide +kernel) (gx:=gap122Cap) (gy:=gap123Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) hp (by decide +kernel) hx hy)

private def box_11000000000001101 : RayRectangle := box_1100000000000110.half false true

private def pw856 := cornerPower qLo qHi (4191741/4194304:ℚ) (9990316551211,9990316551214) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (100867/4194304:ℚ) (27169840523,27169840527) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (68099/4194304:ℚ) (14577371477,14577371481) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (4027901/4194304:ℚ) (9378526047705,9378526047712) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw164,pw841,![pw856,pw857,pw858,pw859]⟩

private def pw860 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap124Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw860.cert.values.hi

private theorem gap124 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap124Cap:ℝ) :=
  momentBlendGap_rational_separated pw860 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001101 : Fin 3 → ℚ := ![(4451/65536:ℚ), (39661/131072:ℚ), (-16176711/16777216:ℚ)]

private def mixed_11000000000001101 : ℚ := (-5119/512:ℚ)

private def form_11000000000001101 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001101 mixed_11000000000001101

private theorem check_11000000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001101) (cross:=mixed_11000000000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001101) (ps:=profiles) box_11000000000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt200 pt201 pt197 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw129] (by decide +kernel) (gx:=gap124Cap) (gy:=gap123Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) hp (by decide +kernel) hx hy)

private theorem check_1100000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110 :=
  adaptiveCornerCheck_split box_1100000000000110 false check_11000000000001100 check_11000000000001101

private def box_1100000000000111 : RayRectangle := box_110000000000011.half true true

private theorem check_1100000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000111) (main:=2) ![(445/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_split box_110000000000011 true check_1100000000000110 check_1100000000000111

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def box_1100000000001000 : RayRectangle := box_110000000000100.half false false

private def pw861 := cornerPower qLo qHi (16638427/16777216:ℚ) (9869202071456,9869202071459) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (138789/16777216:ℚ) (5006449051,5006449054) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (532005/16777216:ℚ) (42116432384,42116432389) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (16245211/16777216:ℚ) (9502090880771,9502090880777) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw841,pw3,![pw861,pw862,pw863,pw864]⟩

private def pw865 := cornerPower qLo qHi (33422991/33554432:ℚ) (9937984275970,9937984275973) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (393585/33554432:ℚ) (8707528522,8707528525) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (917873/33554432:ℚ) (33323871021,33323871025) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (32374415/33554432:ℚ) (9448373723934,9448373723940) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw841,pw177,![pw865,pw866,pw867,pw868]⟩

private def shift_1100000000001000 : Fin 3 → ℚ := ![(-11783/16384:ℚ), (-320807/131072:ℚ), (-7911815/8388608:ℚ)]

private def mixed_1100000000001000 : ℚ := (50957/512:ℚ)

private def form_1100000000001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001000 mixed_1100000000001000

private theorem check_1100000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001000) (cross:=mixed_1100000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001000) (ps:=profiles) box_1100000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt196 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw82] (by decide +kernel) (gx:=gap123Cap) (gy:=gap120Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) hp (by decide +kernel) hx hy)

private def box_1100000000001001 : RayRectangle := box_110000000000100.half false true

private def box_11000000000010010 : RayRectangle := box_1100000000001001.half true false

private def pw869 := cornerPower qLo qHi (33351565/33554432:ℚ) (9904344221000,9904344221004) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (333939/33554432:ℚ) (6710794176,6710794179) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (989299/33554432:ℚ) (37526495623,37526495627) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (32434061/33554432:ℚ) (9475978825633,9475978825639) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw841,pw195,![pw869,pw870,pw871,pw872]⟩

private def pw873 := cornerPower qLo qHi (8364081/8388608:ℚ) (9953697779670,9953697779673) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (57295/8388608:ℚ) (3695283157,3695283160) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (286671/8388608:ℚ) (47419804077,47419804082) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (8069169/8388608:ℚ) (9403202880311,9403202880318) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw151,pw195,![pw873,pw874,pw875,pw876]⟩

private def pw877 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap125Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw877.cert.values.hi

private theorem gap125 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap125Cap:ℝ) :=
  momentBlendGap_rational_separated pw877 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap126Cap : ℚ := 4*(pw855.cert.values.hi)

private theorem gap126 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap126Cap:ℝ) :=
  momentBlendGap_rational_uniform pw855 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010010 : Fin 3 → ℚ := ![(16705/65536:ℚ), (3029/16384:ℚ), (-4051663/4194304:ℚ)]

private def mixed_11000000000010010 : ℚ := (-7097/512:ℚ)

private def form_11000000000010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010010 mixed_11000000000010010

private theorem check_11000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010010) (cross:=mixed_11000000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010010) (ps:=profiles) box_11000000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt203 pt205 pt68 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw129] (by decide +kernel) (gx:=gap125Cap) (gy:=gap126Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap126) hp (by decide +kernel) hx hy)

private def box_11000000000010011 : RayRectangle := box_1100000000001001.half true true

private def pw878 := cornerPower qLo qHi (8383593/8388608:ℚ) (9990526202948,9990526202951) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (70551/8388608:ℚ) (5139334161,5139334164) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (267159/8388608:ℚ) (42407023319,42407023324) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (8055913/8388608:ℚ) (9378730866367,9378730866374) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw151,pw177,![pw878,pw879,pw880,pw881]⟩

private def pw882 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap127Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw882.cert.values.hi

private theorem gap127 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap127Cap:ℝ) :=
  momentBlendGap_rational_separated pw882 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010011 : Fin 3 → ℚ := ![(32935/131072:ℚ), (1747/8192:ℚ), (-126629/131072:ℚ)]

private def mixed_11000000000010011 : ℚ := (-3311/256:ℚ)

private def form_11000000000010011 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010011 mixed_11000000000010011

private theorem check_11000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010011) (cross:=mixed_11000000000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010011) (ps:=profiles) box_11000000000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt205 pt204 pt206 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw129] (by decide +kernel) (gx:=gap125Cap) (gy:=gap127Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap127) hp (by decide +kernel) hx hy)

private theorem check_1100000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001 :=
  adaptiveCornerCheck_split box_1100000000001001 true check_11000000000010010 check_11000000000010011

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_split box_110000000000100 false check_1100000000001000 check_1100000000001001

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def box_11000000000010100 : RayRectangle := box_1100000000001010.half true false

private def pw883 := cornerPower qLo qHi (33362171/33554432:ℚ) (9909336749040,9909336749043) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (585477/33554432:ℚ) (16340127805,16340127808) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (716549/33554432:ℚ) (22506802857,22506802861) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (32444667/33554432:ℚ) (9480890560317,9480890560324) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw164,pw846,![pw883,pw884,pw885,pw886]⟩

private def pw887 := cornerPower qLo qHi (33491319/33554432:ℚ) (9970204623545,9970204623549) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (456329/33554432:ℚ) (11008094598,11008094601) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (849545/33554432:ℚ) (29478590696,29478590700) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (32311671/33554432:ℚ) (9419366911189,9419366911195) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw841,pw846,![pw887,pw888,pw889,pw890]⟩

private def shift_11000000000010100 : Fin 3 → ℚ := ![(9551/65536:ℚ), (7193/32768:ℚ), (-16173209/16777216:ℚ)]

private def mixed_11000000000010100 : ℚ := (-2863/256:ℚ)

private def form_11000000000010100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100 mixed_11000000000010100

private theorem check_11000000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100) (cross:=mixed_11000000000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100) (ps:=profiles) box_11000000000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt196 pt208 pt204 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw82] (by decide +kernel) (gx:=gap123Cap) (gy:=gap122Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) hp (by decide +kernel) hx hy)

private def box_11000000000010101 : RayRectangle := box_1100000000001010.half true true

private def box_110000000000101010 : RayRectangle := box_11000000000010101.half false false

private def pw891 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (33428137/33554432:ℚ) (9940409552829,9940409552833) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (519511/33554432:ℚ) (13519853208,13519853212) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (781655/33554432:ℚ) (25833104333,25833104337) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (32379561/33554432:ℚ) (9450754201521,9450754201527) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw891,pw846,![pw892,pw893,pw894,pw895]⟩

private def pw896 := cornerPower qLo qHi (16745361/16777216:ℚ) (9969922939092,9969922939095) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (293999/16777216:ℚ) (16451784231,16451784235) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (359535/16777216:ℚ) (22632436572,22632436576) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (16155537/16777216:ℚ) (9419091073712,9419091073718) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw891,pw164,![pw896,pw897,pw898,pw899]⟩

private def gap128Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw178.cert.values.hi

private theorem gap128 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap128Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101010 : Fin 3 → ℚ := ![(7715/65536:ℚ), (8263/32768:ℚ), (-16174061/16777216:ℚ)]

private def mixed_110000000000101010 : ℚ := (-2715/256:ℚ)

private def form_110000000000101010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101010 mixed_110000000000101010

private theorem check_110000000000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101010) (cross:=mixed_110000000000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101010) (ps:=profiles) box_110000000000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt208 pt197 pt210 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw129] (by decide +kernel) (gx:=gap128Cap) (gy:=gap124Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap128) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) hp (by decide +kernel) hx hy)

private def box_110000000000101011 : RayRectangle := box_11000000000010101.half false true

private theorem check_110000000000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000101011) (main:=2) ![⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9448544411521,9448544411527),
    (9769611793167,9769611793174),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101 :=
  adaptiveCornerCheck_split box_11000000000010101 false check_110000000000101010 check_110000000000101011

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_split box_1100000000001010 true check_11000000000010100 check_11000000000010101

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private def box_11000000000010110 : RayRectangle := box_1100000000001011.half true false

private def box_110000000000101100 : RayRectangle := box_11000000000010110.half false false

private def box_1100000000001011000 : RayRectangle := box_110000000000101100.half true false

private def pw900 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (8364383/8388608:ℚ) (9954267414769,9954267414772) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (106145/8388608:ℚ) (9819139880,9819139883) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (220833/8388608:ℚ) (31358273171,31358273175) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (8085855/8388608:ℚ) (9434040492217,9434040492223) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw841,pw900,![pw901,pw902,pw903,pw904]⟩

private def pw905 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (16740127/16777216:ℚ) (9964984265878,9964984265881) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (168161/16777216:ℚ) (6786853842,6786853845) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (495841/16777216:ℚ) (37669865936,37669865940) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (16150303/16777216:ℚ) (9414254930517,9414254930523) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw905,pw177,![pw906,pw907,pw908,pw909]⟩

private def pw910 := cornerPower qLo qHi (2094771/2097152:ℚ) (9982011116221,9982011116225) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (22861/2097152:ℚ) (7752756028,7752756032) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (59725/2097152:ℚ) (35520744477,35520744482) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (2016947/2097152:ℚ) (9400652306332,9400652306339) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw905,pw900,![pw910,pw911,pw912,pw913]⟩

private def gap129Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw877.cert.values.hi

private theorem gap129 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap129Cap:ℝ) :=
  momentBlendGap_rational_separated pw877 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw914 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap130Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw196.cert.values.hi

private theorem gap130 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap130Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001011000 : Fin 3 → ℚ := ![(14437/65536:ℚ), (7473/32768:ℚ), (-16201017/16777216:ℚ)]

private def mixed_1100000000001011000 : ℚ := (-1541/128:ℚ)

private def form_1100000000001011000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011000 mixed_1100000000001011000

private theorem check_1100000000001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011000) (cross:=mixed_1100000000001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011000) (ps:=profiles) box_1100000000001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt212 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw165,pw129] (by decide +kernel) (gx:=gap129Cap) (gy:=gap130Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap129) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap130) hp (by decide +kernel) hx hy)

private def box_1100000000001011001 : RayRectangle := box_110000000000101100.half true true

private theorem check_1100000000001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001011001) (main:=2) ![(323/131072:ℚ), (159/262144:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101100 :=
  adaptiveCornerCheck_split box_110000000000101100 true check_1100000000001011000 check_1100000000001011001

private def box_110000000000101101 : RayRectangle := box_11000000000010110.half false true

private theorem check_110000000000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000101101) (main:=2) ![(827/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110 :=
  adaptiveCornerCheck_split box_11000000000010110 false check_110000000000101100 check_110000000000101101

private def box_11000000000010111 : RayRectangle := box_1100000000001011.half true true

private theorem check_11000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010111) (main:=2) ![(323/131072:ℚ), (213/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_split box_1100000000001011 true check_11000000000010110 check_11000000000010111

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9629511313651,9629511313660),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000001) (main:=2) ![(0:ℚ), (1/256:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half true false

private def box_11000000001000000 : RayRectangle := box_1100000000100000.half false false

private def box_110000000010000000 : RayRectangle := box_11000000001000000.half true false

private def pw915 := cornerPower qLo qHi (16707955/16777216:ℚ) (9934647403058,9934647403062) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (102029/16777216:ℚ) (3074178046,3074178049) (by decide +kernel)

private def pw917 := cornerPower qLo qHi (593549/16777216:ℚ) (50095885980,50095885984) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (16150899/16777216:ℚ) (9414805579978,9414805579985) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw151,pw855,![pw915,pw916,pw917,pw918]⟩

private def pw919 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (2091037/2097152:ℚ) (9953824154630,9953824154634) (by decide +kernel)

private def pw921 := cornerPower qLo qHi (6115/2097152:ℚ) (958848635,958848638) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (88035/2097152:ℚ) (65697219458,65697219463) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (2009117/2097152:ℚ) (9342875890721,9342875890728) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw919,pw3,![pw920,pw921,pw922,pw923]⟩

private def pw924 := cornerPower qLo qHi (16751141/16777216:ℚ) (9975377853708,9975377853711) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (58843/16777216:ℚ) (1284923565,1284923568) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (681435/16777216:ℚ) (62351781818,62351781823) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (16063013/16777216:ℚ) (9333735412612,9333735412619) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw919,pw855,![pw924,pw925,pw926,pw927]⟩

private def gap131Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw165.cert.values.hi

private theorem gap131 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap131Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap132Cap : ℚ := 4*(pw914.cert.values.hi)

private theorem gap132 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap132Cap:ℝ) :=
  momentBlendGap_rational_uniform pw914 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010000000 : Fin 3 → ℚ := ![(12249/32768:ℚ), (4279/16384:ℚ), (-4067249/4194304:ℚ)]

private def mixed_110000000010000000 : ℚ := (-537/32:ℚ)

private def form_110000000010000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000000 mixed_110000000010000000

private theorem check_110000000010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000000) (cross:=mixed_110000000010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000000) (ps:=profiles) box_110000000010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt215 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw165,pw152,pw129] (by decide +kernel) (gx:=gap131Cap) (gy:=gap132Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap131) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap132) hp (by decide +kernel) hx hy)

private def box_110000000010000001 : RayRectangle := box_11000000001000000.half true true

private theorem check_110000000010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010000001) (main:=2) ![(1/256:ℚ), (3/65536:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000000 :=
  adaptiveCornerCheck_split box_11000000001000000 true check_110000000010000000 check_110000000010000001

private def box_11000000001000001 : RayRectangle := box_1100000000100000.half false true

private theorem check_11000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001000001) (main:=2) ![(5853/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_split box_1100000000100000 false check_11000000001000000 check_11000000001000001

private def box_1100000000100001 : RayRectangle := box_110000000010000.half true true

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100001) (main:=2) ![(1/256:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 true check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010001) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001001) (main:=2) ![(1/256:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101) (main:=2) ![(1/256:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000011) (main:=2) ![(1/256:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000001) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000001) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100001) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110001) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11001) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1101) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaLowerHigh9QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh9QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

