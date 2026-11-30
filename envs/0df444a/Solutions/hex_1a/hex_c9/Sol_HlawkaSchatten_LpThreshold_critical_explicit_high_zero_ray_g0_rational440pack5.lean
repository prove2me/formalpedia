-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0_rational440pack5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:58:24.993194+00:00
-- url     : https://prove2.me/submissions/8eaabdb7-bd5a-4c98-b958-040670cc56ae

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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG0RationalPack440Bin5P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def box_1100000000101 : RayRectangle := ⟨⟨(1/32:ℚ),(1/16:ℚ)⟩,⟨(1/64:ℚ),(1/32:ℚ)⟩⟩

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def box_110000000010100 : RayRectangle := box_11000000001010.half true false

private def box_1100000000101000 : RayRectangle := box_110000000010100.half false false

private def box_11000000001010000 : RayRectangle := box_1100000000101000.half true false

private def box_110000000010100000 : RayRectangle := box_11000000001010000.half false false

private def box_1100000000101000000 : RayRectangle := box_110000000010100000.half true false

private def box_11000000001010000000 : RayRectangle := box_1100000000101000000.half false false

private def box_110000000010100000000 : RayRectangle := box_11000000001010000000.half true false

private def box_1100000000101000000000 : RayRectangle := box_110000000010100000000.half false false

private def box_11000000001010000000000 : RayRectangle := box_1100000000101000000000.half true false

private def box_110000000010100000000000 : RayRectangle := box_11000000001010000000000.half false false

private def pw0 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (16765073/16777216:ℚ) (9988530799760,9988530799763) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (274287/16777216:ℚ) (14738091167,14738091170) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (536431/16777216:ℚ) (42673131502,42673131507) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15978641/16777216:ℚ) (9256150439424,9256150439432) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (33/2048:ℚ) (14403029479,14403029483) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (2096151/2097152:ℚ) (9992435808380,9992435808384) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34793/2097152:ℚ) (15085092353,15085092357) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (66537/2097152:ℚ) (42152951252,42152951257) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1996823/2097152:ℚ) (9252425816510,9252425816517) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (65/2048:ℚ) (42176048249,42176048253) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2096115/2097152:ℚ) (9992163808876,9992163808879) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33805/2097152:ℚ) (14411812646,14411812650) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (67597/2097152:ℚ) (43222262450,43222262454) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (1996787/2097152:ℚ) (9252161432464,9252161432472) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (33546147/33554432:ℚ) (9996086816198,9996086816202) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (548957/33554432:ℚ) (14754403363,14754403367) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1073245/33554432:ℚ) (42697279090,42697279095) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (31940515/33554432:ℚ) (9248454382516,9248454382524) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (65/2048:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((65/2048:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (33/2048:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((33/2048:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_110000000010100000000000 : Fin 3 → ℚ := ![(841/4096:ℚ), (1145/4096:ℚ), (-8035825/8388608:ℚ)]

private def mixed_110000000010100000000000 : ℚ := (-37/4:ℚ)

private def form_110000000010100000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000000 mixed_110000000010100000000000

private theorem check_110000000010100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000000) (cross:=mixed_110000000010100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000000) (ps:=profiles) box_110000000010100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_110000000010100000000001 : RayRectangle := box_11000000001010000000000.half false true

private def pw26 := cornerPower qLo qHi (33/1024:ℚ) (43209088440,43209088444) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16772749/16777216:ℚ) (9995780303406,9995780303409) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (266611/16777216:ℚ) (14089745589,14089745592) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (545139/16777216:ℚ) (43776271389,43776271393) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (15969933/16777216:ℚ) (9248156538862,9248156538870) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw26,pw1,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (16776921/16777216:ℚ) (9999721311608,9999721311611) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (270631/16777216:ℚ) (14427948418,14427948421) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (540967/16777216:ℚ) (43246460886,43246460891) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (15965913/16777216:ℚ) (9244467058986,9244467058994) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw26,pw6,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower (2-qHi) (2-qLo) (2048/65:ℚ) (41869625533642,41869625535186) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (65/2048:ℚ) (33/1024:ℚ) pw35.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((65/2048:ℚ):ℝ) ((33/1024:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(65/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000001 : Fin 3 → ℚ := ![(859/4096:ℚ), (1145/4096:ℚ), (-8036995/8388608:ℚ)]

private def mixed_110000000010100000000001 : ℚ := (-37/4:ℚ)

private def form_110000000010100000000001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000001 mixed_110000000010100000000001

private theorem check_110000000010100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000001) (cross:=mixed_110000000010100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000001) (ps:=profiles) box_110000000010100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_11000000001010000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000000 :=
  adaptiveCornerCheck_split box_11000000001010000000000 false check_110000000010100000000000 check_110000000010100000000001

private def box_11000000001010000000001 : RayRectangle := box_1100000000101000000000.half true true

private def box_110000000010100000000010 : RayRectangle := box_11000000001010000000001.half false false

private def box_1100000000101000000000100 : RayRectangle := box_110000000010100000000010.half true false

private def pw36 := cornerPower qLo qHi (67/4096:ℚ) (14750441826,14750441830) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (33542537/33554432:ℚ) (9994381912326,9994381912329) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (560759/33554432:ℚ) (15260312155,15260312159) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1060471/33554432:ℚ) (41894621665,41894621670) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (31945097/33554432:ℚ) (9250557286976,9250557286984) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw36,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (33550287/33554432:ℚ) (9998042156636,9998042156639) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (553009/33554432:ℚ) (14927387939,14927387943) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1069105/33554432:ℚ) (42436525598,42436525602) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (31936463/33554432:ℚ) (9246594868065,9246594868073) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw11,pw36,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (2048/33:ℚ) (55473539175107,55473539177552) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (33/2048:ℚ) (67/4096:ℚ) pw46.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((33/2048:ℚ):ℝ) ((67/4096:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(33/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000000100 : Fin 3 → ℚ := ![(1715/8192:ℚ), (1191/4096:ℚ), (-8037343/8388608:ℚ)]

private def mixed_1100000000101000000000100 : ℚ := (-19/2:ℚ)

private def form_1100000000101000000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000000100 mixed_1100000000101000000000100

private theorem check_1100000000101000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000000100) (cross:=mixed_1100000000101000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000000100) (ps:=profiles) box_1100000000101000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1100000000101000000000101 : RayRectangle := box_110000000010100000000010.half true true

private def box_11000000001010000000001010 : RayRectangle := box_1100000000101000000000101.half false false

private def pw47 := cornerPower qLo qHi (17/1024:ℚ) (15100900715,15100900719) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (4193331/4194304:ℚ) (9996323433223,9996323433226) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (70605/4194304:ℚ) (15436710810,15436710814) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (132045/4194304:ℚ) (41637503367,41637503371) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (3992627/4194304:ℚ) (9248684307389,9248684307396) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (129/4096:ℚ) (41662995193,41662995197) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2096651/2097152:ℚ) (9996213861809,9996213861812) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (34805/2097152:ℚ) (15093339432,15093339436) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (66549/2097152:ℚ) (42165001277,42165001281) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (1996299/2097152:ℚ) (9248577834930,9248577834938) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw52,pw36,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (33550537/33554432:ℚ) (9998160237269,9998160237272) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (560951/33554432:ℚ) (15268594454,15268594457) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1060663/33554432:ℚ) (41906644384,41906644389) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (31936713/33554432:ℚ) (9246709592257,9246709592265) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw47,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (129/4096:ℚ) pw21.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((129/4096:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (4096/67:ℚ) (55128391320343,55128391322764) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (67/4096:ℚ) (17/1024:ℚ) pw61.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((67/4096:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(67/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000001010 : Fin 3 → ℚ := ![(887/4096:ℚ), (1265/4096:ℚ), (-4019783/4194304:ℚ)]

private def mixed_11000000001010000000001010 : ℚ := (-10:ℚ)

private def form_11000000001010000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000001010 mixed_11000000001010000000001010

private theorem check_11000000001010000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000001010) (cross:=mixed_11000000001010000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000001010) (ps:=profiles) box_11000000001010000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000000001010000000001011 : RayRectangle := box_1100000000101000000000101.half false true

private def box_110000000010100000000010110 : RayRectangle := box_11000000001010000000001011.half true false

private def pw62 := cornerPower qLo qHi (135/8192:ℚ) (14925291629,14925291633) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (16774239/16777216:ℚ) (9997187740516,9997187740519) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (279457/16777216:ℚ) (15180809029,15180809033) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (531361/16777216:ℚ) (42035655536,42035655540) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (15969375/16777216:ℚ) (9247644384554,9247644384561) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw62,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (33552353/33554432:ℚ) (9999017990431,9999017990434) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (555039/33554432:ℚ) (15014330503,15014330507) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (1067039/33554432:ℚ) (42306621406,42306621410) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (31934433/33554432:ℚ) (9245663327076,9245663327084) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw11,pw62,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower (2-qHi) (2-qLo) (4096/129:ℚ) (42004030381478,42004030383029) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (129/4096:ℚ) (65/2048:ℚ) pw71.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((129/4096:ℚ):ℝ) ((65/2048:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(129/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (67/4096:ℚ) (135/8192:ℚ) pw61.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((67/4096:ℚ):ℝ) ((135/8192:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(67/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000010110 : Fin 3 → ℚ := ![(761/4096:ℚ), (251/1024:ℚ), (-16062677/16777216:ℚ)]

private def mixed_110000000010100000000010110 : ℚ := (-8:ℚ)

private def form_110000000010100000000010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000010110 mixed_110000000010100000000010110

private theorem check_110000000010100000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000010110) (cross:=mixed_110000000010100000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000010110) (ps:=profiles) box_110000000010100000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt7 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_110000000010100000000010111 : RayRectangle := box_11000000001010000000001011.half true true

private def box_1100000000101000000000101110 : RayRectangle := box_110000000010100000000010111.half false false

private def pw73 := cornerPower qLo qHi (259/8192:ℚ) (41919232032,41919232037) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (2096901/2097152:ℚ) (9998103086178,9998103086181) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (34811/2097152:ℚ) (15097463595,15097463599) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (66555/2097152:ℚ) (42171026765,42171026770) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1996037/2097152:ℚ) (9246654065682,9246654065690) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw73,pw62,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (16776239/16777216:ℚ) (9999077032810,9999077032813) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (279505/16777216:ℚ) (15184941997,15184942000) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (531409/16777216:ℚ) (42041674196,42041674201) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (15967279/16777216:ℚ) (9245720686973,9245720686981) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw73,pw47,![pw78,pw79,pw80,pw81]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (129/4096:ℚ) (259/8192:ℚ) pw71.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((129/4096:ℚ):ℝ) ((259/8192:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(129/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (8192/135:ℚ) (54958538612826,54958538615235) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (135/8192:ℚ) (17/1024:ℚ) pw82.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((135/8192:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(135/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000000101110 : Fin 3 → ℚ := ![(515/2048:ℚ), (763/2048:ℚ), (-16097783/16777216:ℚ)]

private def mixed_1100000000101000000000101110 : ℚ := (-12:ℚ)

private def form_1100000000101000000000101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000000101110 mixed_1100000000101000000000101110

private theorem check_1100000000101000000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000000101110) (cross:=mixed_1100000000101000000000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000000101110) (ps:=profiles) box_1100000000101000000000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1100000000101000000000101111 : RayRectangle := box_110000000010100000000010111.half false true

private def box_11000000001010000000001011110 : RayRectangle := box_1100000000101000000000101111.half true false

private def pw83 := cornerPower qLo qHi (271/16384:ℚ) (15013001408,15013001411) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (4193931/4194304:ℚ) (9998590527448,9998590527451) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (69749/4194304:ℚ) (15141136471,15141136475) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (132981/4194304:ℚ) (42106269417,42106269421) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3991947/4194304:ℚ) (9246187830869,9246187830877) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw73,pw83,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (33553385/33554432:ℚ) (9999505448163,9999505448166) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (556055/33554432:ℚ) (15057914551,15057914555) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1066007/33554432:ℚ) (42241787251,42241787255) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (31933417/33554432:ℚ) (9245197110700,9245197110708) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw11,pw83,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower (2-qHi) (2-qLo) (8192/259:ℚ) (41936644378184,41936644379731) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (259/8192:ℚ) (65/2048:ℚ) pw92.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((259/8192:ℚ):ℝ) ((65/2048:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(259/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower qLo qHi (1/32768:ℚ) (696916,696919) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (135/8192:ℚ) (271/16384:ℚ) pw82.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((135/8192:ℚ):ℝ) ((271/16384:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(135/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000001011110 : Fin 3 → ℚ := ![(111/2048:ℚ), (-1/128:ℚ), (-15992877/16777216:ℚ)]

private def mixed_11000000001010000000001011110 : ℚ := (0:ℚ)

private def form_11000000001010000000001011110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000001011110 mixed_11000000001010000000001011110

private theorem check_11000000001010000000001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000001011110) (cross:=mixed_11000000001010000000001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000001011110) (ps:=profiles) box_11000000001010000000001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000000001010000000001011111 : RayRectangle := box_1100000000101000000000101111.half true true

private def box_110000000010100000000010111110 : RayRectangle := box_11000000001010000000001011111.half false false

private def pw94 := cornerPower qLo qHi (519/16384:ℚ) (42047567776,42047567781) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (33552417/33554432:ℚ) (9999048220113,9999048220116) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (557023/33554432:ℚ) (15099482868,15099482872) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1064927/33554432:ℚ) (42173976860,42173976865) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31934497/33554432:ℚ) (9245692695327,9245692695335) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw94,pw83,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (4194181/4194304:ℚ) (9999535206041,9999535206044) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (69755/4194304:ℚ) (15143200908,15143200912) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (132987/4194304:ℚ) (42109280572,42109280576) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3991685/4194304:ℚ) (9245226019534,9245226019542) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw94,pw47,![pw99,pw100,pw101,pw102]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (259/8192:ℚ) (519/16384:ℚ) pw92.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((259/8192:ℚ):ℝ) ((519/16384:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(259/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (16384/271:ℚ) (54874278389756,54874278392159) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (271/16384:ℚ) (17/1024:ℚ) pw103.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((271/16384:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(271/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000010111110 : Fin 3 → ℚ := ![(163/512:ℚ), (1/2:ℚ), (-8066769/8388608:ℚ)]

private def mixed_110000000010100000000010111110 : ℚ := (-16:ℚ)

private def form_110000000010100000000010111110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000010111110 mixed_110000000010100000000010111110

private theorem check_110000000010100000000010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000010111110) (cross:=mixed_110000000010100000000010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000010111110) (ps:=profiles) box_110000000010100000000010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110000000010100000000010111111 : RayRectangle := box_11000000001010000000001011111.half false true

private theorem check_110000000010100000000010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000010111111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000010111111) (main:=2) ![⟨(42111789929,42111789933),
    (1327374471041,1327374471093),
    (1328869951017,1328869951069)⟩,⟨(15056927389,15056927392),
    (907649502173,907649502216),
    (909607196120,909607196163)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9245677552318,9245677552326),
    (9714326826874,9714326826882),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001011111 :=
  adaptiveCornerCheck_split box_11000000001010000000001011111 false check_110000000010100000000010111110 check_110000000010100000000010111111

private theorem check_1100000000101000000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000101111 :=
  adaptiveCornerCheck_split box_1100000000101000000000101111 true check_11000000001010000000001011110 check_11000000001010000000001011111

private theorem check_110000000010100000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000010111 :=
  adaptiveCornerCheck_split box_110000000010100000000010111 false check_1100000000101000000000101110 check_1100000000101000000000101111

private theorem check_11000000001010000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001011 :=
  adaptiveCornerCheck_split box_11000000001010000000001011 true check_110000000010100000000010110 check_110000000010100000000010111

private theorem check_1100000000101000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000101 :=
  adaptiveCornerCheck_split box_1100000000101000000000101 false check_11000000001010000000001010 check_11000000001010000000001011

private theorem check_110000000010100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000010 :=
  adaptiveCornerCheck_split box_110000000010100000000010 true check_1100000000101000000000100 check_1100000000101000000000101

private def box_110000000010100000000011 : RayRectangle := box_11000000001010000000001.half false true

private def box_1100000000101000000000110 : RayRectangle := box_110000000010100000000011.half true false

private def box_11000000001010000000001100 : RayRectangle := box_1100000000101000000000110.half false false

private def pw104 := cornerPower qLo qHi (131/4096:ℚ) (42691415113,42691415118) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (33549999/33554432:ℚ) (9997906128386,9997906128389) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (545105/33554432:ℚ) (14590648014,14590648017) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1077585/33554432:ℚ) (42971261773,42971261778) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (31936175/33554432:ℚ) (9246462706446,9246462706454) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw104,pw6,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (8388537/8388608:ℚ) (9999865851330,9999865851333) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (137287/8388608:ℚ) (14762540655,14762540659) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (268359/8388608:ℚ) (42709323244,42709323249) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (7983033/8388608:ℚ) (9244607469542,9244607469550) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw104,pw36,![pw109,pw110,pw111,pw112]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (65/2048:ℚ) (131/4096:ℚ) pw35.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((65/2048:ℚ):ℝ) ((131/4096:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(65/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000001100 : Fin 3 → ℚ := ![(419/2048:ℚ), (563/2048:ℚ), (-16072151/16777216:ℚ)]

private def mixed_11000000001010000000001100 : ℚ := (-9:ℚ)

private def form_11000000001010000000001100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000001100 mixed_11000000001010000000001100

private theorem check_11000000001010000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000001100) (cross:=mixed_11000000001010000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000001100) (ps:=profiles) box_11000000001010000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap14Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_11000000001010000000001101 : RayRectangle := box_1100000000101000000000110.half false true

private def box_110000000010100000000011010 : RayRectangle := box_11000000001010000000001101.half true false

private def box_1100000000101000000000110100 : RayRectangle := box_110000000010100000000011010.half false false

private def pw113 := cornerPower qLo qHi (133/8192:ℚ) (14576353652,14576353656) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (33552075/33554432:ℚ) (9998886680643,9998886680646) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (547125/33554432:ℚ) (14676437682,14676437686) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1075509/33554432:ℚ) (42840123923,42840123927) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31934155/33554432:ℚ) (9245535759134,9245535759142) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw104,pw113,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (263/8192:ℚ) (42949963925,42949963930) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16775961/16777216:ℚ) (9998814413297,9998814413300) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (271591/16777216:ℚ) (14509150542,14509150546) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (539879/16777216:ℚ) (43108685363,43108685367) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (15967001/16777216:ℚ) (9245465551156,9245465551164) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw118,pw6,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (2097125/2097152:ℚ) (9999795943133,9999795943136) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (34075/2097152:ℚ) (14594678516,14594678519) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (67355/2097152:ℚ) (42977266322,42977266327) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1995749/2097152:ℚ) (9244539558456,9244539558464) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw118,pw113,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (4096/131:ℚ) (41736675760613,41736675762148) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (131/4096:ℚ) (263/8192:ℚ) pw127.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((131/4096:ℚ):ℝ) ((263/8192:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(131/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (33/2048:ℚ) (133/8192:ℚ) pw46.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((33/2048:ℚ):ℝ) ((133/8192:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(33/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000000110100 : Fin 3 → ℚ := ![(389/2048:ℚ), (31/128:ℚ), (-16064093/16777216:ℚ)]

private def mixed_1100000000101000000000110100 : ℚ := (-8:ℚ)

private def form_1100000000101000000000110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000000110100 mixed_1100000000101000000000110100

private theorem check_1100000000101000000000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000000110100) (cross:=mixed_1100000000101000000000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000000110100) (ps:=profiles) box_1100000000101000000000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1100000000101000000000110101 : RayRectangle := box_110000000010100000000011010.half false true

private def box_11000000001010000000001101010 : RayRectangle := box_1100000000101000000000110101.half true false

private def box_110000000010100000000011010100 : RayRectangle := box_11000000001010000000001101010.half false false

private def pw128 := cornerPower qLo qHi (265/16384:ℚ) (14489595916,14489595920) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (33552961/33554432:ℚ) (9999305173770,9999305173773) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (544191/33554432:ℚ) (14551891338,14551891342) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1078719/33554432:ℚ) (43042957331,43042957336) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31932993/33554432:ℚ) (9245002550527,9245002550535) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw118,pw128,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (527/16384:ℚ) (43079454276,43079454281) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33552883/33554432:ℚ) (9999268331000,9999268331003) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (542221/33554432:ℚ) (14468486163,14468486166) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1080845/33554432:ℚ) (43177489527,43177489531) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (31932915/33554432:ℚ) (9244966758962,9244966758970) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw133,pw6,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (16776961/16777216:ℚ) (9999759099696,9999759099699) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (271615/16777216:ℚ) (14511182750,14511182754) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (539903/16777216:ℚ) (43111722778,43111722783) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (15965953/16777216:ℚ) (9244503767552,9244503767560) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw133,pw128,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower (2-qHi) (2-qLo) (8192/263:ℚ) (41670738162233,41670738163764) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (263/8192:ℚ) (527/16384:ℚ) pw142.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((263/8192:ℚ):ℝ) ((527/16384:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(263/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (33/2048:ℚ) (265/16384:ℚ) pw46.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((33/2048:ℚ):ℝ) ((265/16384:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(33/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000011010100 : Fin 3 → ℚ := ![(63/1024:ℚ), (-15/1024:ℚ), (-3998731/4194304:ℚ)]

private def mixed_110000000010100000000011010100 : ℚ := (0:ℚ)

private def form_110000000010100000000011010100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000011010100 mixed_110000000010100000000011010100

private theorem check_110000000010100000000011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000011010100) (cross:=mixed_110000000010100000000011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000011010100) (ps:=profiles) box_110000000010100000000011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_110000000010100000000011010101 : RayRectangle := box_11000000001010000000001101010.half false true

private theorem check_110000000010100000000011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000011010101) (main:=2) ![⟨(43144253388,43144253393),
    (1339305083272,1339305083324),
    (1340791107991,1340791108043)⟩,⟨(14446288766,14446288770),
    (893860738660,893860738702),
    (895839771753,895839771796)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713962371221,9713962371229),
    (9714691272826,9714691272834)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001101010 :=
  adaptiveCornerCheck_split box_11000000001010000000001101010 false check_110000000010100000000011010100 check_110000000010100000000011010101

private def box_11000000001010000000001101011 : RayRectangle := box_1100000000101000000000110101.half true true

private theorem check_11000000001010000000001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001101011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000001101011) (main:=2) ![⟨(43079454276,43079454281),
    (1337817887775,1337817887827),
    (1340791107991,1340791108043)⟩,⟨(14532950891,14532950894),
    (895839771753,895839771796),
    (897815707743,897815707786)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244267915952,9244267915960),
    (9713597905866,9713597905874),
    (9714691272826,9714691272834)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000110101 :=
  adaptiveCornerCheck_split box_1100000000101000000000110101 true check_11000000001010000000001101010 check_11000000001010000000001101011

private theorem check_110000000010100000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011010 :=
  adaptiveCornerCheck_split box_110000000010100000000011010 false check_1100000000101000000000110100 check_1100000000101000000000110101

private def box_110000000010100000000011011 : RayRectangle := box_11000000001010000000001101.half true true

private theorem check_110000000010100000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000011011) (main:=2) ![⟨(42949963925,42949963930),
    (1334839971835,1334839971887),
    (1340791107991,1340791108043)⟩,⟨(14663302388,14663302391),
    (897815707743,897815707786),
    (901758354115,901758354158)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9712868946045,9712868946053),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001101 :=
  adaptiveCornerCheck_split box_11000000001010000000001101 true check_110000000010100000000011010 check_110000000010100000000011011

private theorem check_1100000000101000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000110 :=
  adaptiveCornerCheck_split box_1100000000101000000000110 false check_11000000001010000000001100 check_11000000001010000000001101

private def box_1100000000101000000000111 : RayRectangle := box_110000000010100000000011.half true true

private def box_11000000001010000000001110 : RayRectangle := box_1100000000101000000000111.half false false

private def box_110000000010100000000011100 : RayRectangle := box_11000000001010000000001110.half true false

private def box_1100000000101000000000111000 : RayRectangle := box_110000000010100000000011100.half false false

private def pw143 := cornerPower qLo qHi (261/8192:ℚ) (42433442916,42433442921) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33552219/33554432:ℚ) (9998954697144,9998954697147) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (551077/33554432:ℚ) (14844815802,14844815806) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1071269/33554432:ℚ) (42572749297,42572749302) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (31934299/33554432:ℚ) (9245601837411,9245601837419) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw143,pw36,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (33554287/33554432:ℚ) (9999931508518,9999931508521) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (553105/33554432:ℚ) (14931495310,14931495313) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1069201/33554432:ℚ) (42442565377,42442565382) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (31932271/33554432:ℚ) (9244671251068,9244671251076) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw143,pw62,![pw148,pw149,pw150,pw151]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (65/2048:ℚ) (261/8192:ℚ) pw35.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((65/2048:ℚ):ℝ) ((261/8192:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(65/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000000111000 : Fin 3 → ℚ := ![(3/16:ℚ), (251/1024:ℚ), (-16063587/16777216:ℚ)]

private def mixed_1100000000101000000000111000 : ℚ := (-8:ℚ)

private def form_1100000000101000000000111000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000000111000 mixed_1100000000101000000000111000

private theorem check_1100000000101000000000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000000111000) (cross:=mixed_1100000000101000000000111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000000111000) (ps:=profiles) box_1100000000101000000000111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt12 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap19Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1100000000101000000000111001 : RayRectangle := box_110000000010100000000011100.half false true

private theorem check_1100000000101000000000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000111001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101000000000111001) (main:=2) ![⟨(42562356881,42562356885),
    (1331857334787,1331857334839),
    (1334839971835,1334839971887)⟩,⟨(14837771671,14837771675),
    (901758354115,901758354158),
    (905688807705,905688807748)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713597905866,9713597905874),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011100 :=
  adaptiveCornerCheck_split box_110000000010100000000011100 false check_1100000000101000000000111000 check_1100000000101000000000111001

private def box_110000000010100000000011101 : RayRectangle := box_11000000001010000000001110.half true true

private theorem check_110000000010100000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000011101) (main:=2) ![⟨(42433442916,42433442921),
    (1328869951017,1328869951069),
    (1334839971835,1334839971887)⟩,⟨(15013001408,15013001411),
    (905688807705,905688807748),
    (909607196120,909607196163)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9712868946045,9712868946053),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001110 :=
  adaptiveCornerCheck_split box_11000000001010000000001110 true check_110000000010100000000011100 check_110000000010100000000011101

private def box_11000000001010000000001111 : RayRectangle := box_1100000000101000000000111.half false true

private theorem check_11000000001010000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001010000000001111) (main:=2) ![(2125/524288:ℚ), (1453/1048576:ℚ), (1:ℚ)] ![(4557/1048576:ℚ), (1595/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000111 :=
  adaptiveCornerCheck_split box_1100000000101000000000111 false check_11000000001010000000001110 check_11000000001010000000001111

private theorem check_110000000010100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000011 :=
  adaptiveCornerCheck_split box_110000000010100000000011 true check_1100000000101000000000110 check_1100000000101000000000111

private theorem check_11000000001010000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000001 :=
  adaptiveCornerCheck_split box_11000000001010000000001 false check_110000000010100000000010 check_110000000010100000000011

private theorem check_1100000000101000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000000 :=
  adaptiveCornerCheck_split box_1100000000101000000000 true check_11000000001010000000000 check_11000000001010000000001

private def box_1100000000101000000001 : RayRectangle := box_110000000010100000000.half false true

private def box_11000000001010000000010 : RayRectangle := box_1100000000101000000001.half true false

private def box_110000000010100000000100 : RayRectangle := box_11000000001010000000010.half false false

private def box_1100000000101000000001000 : RayRectangle := box_110000000010100000000100.half true false

private def box_11000000001010000000010000 : RayRectangle := box_1100000000101000000001000.half false false

private def pw152 := cornerPower qLo qHi (65/4096:ℚ) (14058682749,14058682752) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33549675/33554432:ℚ) (9997753097420,9997753097423) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (537237/33554432:ℚ) (14258266591,14258266595) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1086101/33554432:ℚ) (43510751038,43510751043) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (31935851/33554432:ℚ) (9246314025459,9246314025467) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw26,pw152,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (133/4096:ℚ) (43729060959,43729060964) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16774657/16777216:ℚ) (9997582591714,9997582591717) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (264703/16777216:ℚ) (13930263633,13930263636) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (547327/16777216:ℚ) (44055080569,44055080574) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (15967745/16777216:ℚ) (9246148366510,9246148366518) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw157,pw1,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (8388375/8388608:ℚ) (9999559768124,9999559768127) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (133353/8388608:ℚ) (14097703754,14097703757) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (272617/8388608:ℚ) (43788363336,43788363341) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7982871/8388608:ℚ) (9244310130472,9244310130480) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw157,pw152,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (1024/33:ℚ) (41605154381344,41605154382871) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (33/1024:ℚ) (133/4096:ℚ) pw166.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((33/1024:ℚ):ℝ) ((133/4096:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(33/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (65/4096:ℚ) pw22.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((65/4096:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000010000 : Fin 3 → ℚ := ![(107/512:ℚ), (1107/4096:ℚ), (-8036637/8388608:ℚ)]

private def mixed_11000000001010000000010000 : ℚ := (-9:ℚ)

private def form_11000000001010000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000010000 mixed_11000000001010000000010000

private theorem check_11000000001010000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000010000) (cross:=mixed_11000000001010000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000010000) (ps:=profiles) box_11000000001010000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11000000001010000000010001 : RayRectangle := box_1100000000101000000001000.half false true

private def box_110000000010100000000100010 : RayRectangle := box_11000000001010000000010001.half true false

private def box_1100000000101000000001000100 : RayRectangle := box_110000000010100000000100010.half false false

private def pw167 := cornerPower qLo qHi (129/8192:ℚ) (13887665063,13887665067) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2096963/2097152:ℚ) (9998571634213,9998571634216) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (33213/2097152:ℚ) (14013849600,14013849604) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (68285/2097152:ℚ) (43921583515,43921583520) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1995843/2097152:ℚ) (9245229690500,9245229690508) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw157,pw167,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (267/8192:ℚ) (43989907166,43989907171) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (16775609/16777216:ℚ) (9998481891522,9998481891525) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (263751/16777216:ℚ) (13850940637,13850940641) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (548423/16777216:ℚ) (44194985456,44194985461) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (15966649/16777216:ℚ) (9245142505216,9245142505224) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw172,pw1,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (16776657/16777216:ℚ) (9999471911546,9999471911549) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (264751/16777216:ℚ) (13934267537,13934267541) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (547375/16777216:ℚ) (44061204362,44061204366) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (15965649/16777216:ℚ) (9244224783798,9244224783806) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw172,pw167,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (4096/133:ℚ) (41475035401398,41475035402917) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (133/4096:ℚ) (267/8192:ℚ) pw181.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((133/4096:ℚ):ℝ) ((267/8192:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(133/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (129/8192:ℚ) pw22.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((129/8192:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000001000100 : Fin 3 → ℚ := ![(25/128:ℚ), (243/1024:ℚ), (-8032849/8388608:ℚ)]

private def mixed_1100000000101000000001000100 : ℚ := (-8:ℚ)

private def form_1100000000101000000001000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000001000100 mixed_1100000000101000000001000100

private theorem check_1100000000101000000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000001000100) (cross:=mixed_1100000000101000000001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000001000100) (ps:=profiles) box_1100000000101000000001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1100000000101000000001000101 : RayRectangle := box_110000000010100000000100010.half false true

private def box_11000000001010000000010001010 : RayRectangle := box_1100000000101000000001000101.half true false

private def pw182 := cornerPower qLo qHi (257/16384:ℚ) (13802446219,13802446223) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (16776133/16777216:ℚ) (9998976897012,9998976897015) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (264251/16777216:ℚ) (13892581030,13892581034) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (547899/16777216:ℚ) (44128076198,44128076203) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (15966149/16777216:ℚ) (9244683640304,9244683640312) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw172,pw182,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (67/2048:ℚ) (44251325481,44251325486) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1048535/1048576:ℚ) (9999380276494,9999380276497) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (16425/1048576:ℚ) (13771868006,13771868010) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (34345/1048576:ℚ) (44335181866,44335181871) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (997847/1048576:ℚ) (9244135766610,9244135766618) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw187,pw1,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (33554169/33554432:ℚ) (9999875770752,9999875770755) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (526599/33554432:ℚ) (13813379014,13813379018) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (1097991/33554432:ℚ) (44268130411,44268130416) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (31930105/33554432:ℚ) (9243677378982,9243677378990) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw187,pw182,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower (2-qHi) (2-qLo) (8192/267:ℚ) (41410493870055,41410493871569) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (267/8192:ℚ) (67/2048:ℚ) pw196.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((267/8192:ℚ):ℝ) ((67/2048:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(267/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (257/16384:ℚ) pw22.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((257/16384:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000010001010 : Fin 3 → ℚ := ![(201/1024:ℚ), (243/1024:ℚ), (-2008279/2097152:ℚ)]

private def mixed_11000000001010000000010001010 : ℚ := (-8:ℚ)

private def form_11000000001010000000010001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000010001010 mixed_11000000001010000000010001010

private theorem check_11000000001010000000010001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000010001010) (cross:=mixed_11000000001010000000010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000010001010) (ps:=profiles) box_11000000001010000000010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11000000001010000000010001011 : RayRectangle := box_1100000000101000000001000101.half true true

private def box_110000000010100000000100010110 : RayRectangle := box_11000000001010000000010001011.half false false

private def pw197 := cornerPower qLo qHi (535/16384:ℚ) (44120544866,44120544871) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (16776609/16777216:ℚ) (9999426566327,9999426566330) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (263775/16777216:ℚ) (13852938322,13852938325) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (548447/16777216:ℚ) (44198050899,44198050903) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (15965601/16777216:ℚ) (9244180734016,9244180734024) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw197,pw182,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (33554267/33554432:ℚ) (9999922061431,9999922061434) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (528549/33554432:ℚ) (13894539263,13894539267) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1095845/33554432:ℚ) (44131076098,44131076103) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31930203/33554432:ℚ) (9243722345566,9243722345574) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw197,pw167,![pw202,pw203,pw204,pw205]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (267/8192:ℚ) (535/16384:ℚ) pw196.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((267/8192:ℚ):ℝ) ((535/16384:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(267/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw206 := cornerPower (2-qHi) (2-qLo) (16384/257:ℚ) (56095715986399,56095715988887) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (257/16384:ℚ) (129/8192:ℚ) pw206.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((257/16384:ℚ):ℝ) ((129/8192:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw206 (B:=(257/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000100010110 : Fin 3 → ℚ := ![(329/1024:ℚ), (255/512:ℚ), (-2016823/2097152:ℚ)]

private def mixed_110000000010100000000100010110 : ℚ := (-16:ℚ)

private def form_110000000010100000000100010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000100010110 mixed_110000000010100000000100010110

private theorem check_110000000010100000000100010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000100010110) (cross:=mixed_110000000010100000000100010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000100010110) (ps:=profiles) box_110000000010100000000100010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_110000000010100000000100010111 : RayRectangle := box_11000000001010000000010001011.half false true

private theorem check_110000000010100000000100010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100010111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000100010111) (main:=2) ![⟨(44185917316,44185917321),
    (1351160760948,1351160761000),
    (1352637531174,1352637531227)⟩,⟨(13845031442,13845031446),
    (879919373076,879919373118),
    (881920559766,881920559808)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9713597905866,9713597905874),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000010001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010001011 :=
  adaptiveCornerCheck_split box_11000000001010000000010001011 false check_110000000010100000000100010110 check_110000000010100000000100010111

private theorem check_1100000000101000000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000101 :=
  adaptiveCornerCheck_split box_1100000000101000000001000101 true check_11000000001010000000010001010 check_11000000001010000000010001011

private theorem check_110000000010100000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100010 :=
  adaptiveCornerCheck_split box_110000000010100000000100010 false check_1100000000101000000001000100 check_1100000000101000000001000101

private def box_110000000010100000000100011 : RayRectangle := box_11000000001010000000010001.half true true

private def box_1100000000101000000001000110 : RayRectangle := box_110000000010100000000100011.half false false

private def box_11000000001010000000010001100 : RayRectangle := box_1100000000101000000001000110.half true false

private def box_110000000010100000000100011000 : RayRectangle := box_11000000001010000000010001100.half false false

private def pw207 := cornerPower qLo qHi (259/16384:ℚ) (13973077343,13973077347) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (16776227/16777216:ℚ) (9999065696663,9999065696666) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (266205/16777216:ℚ) (14055753598,14055753602) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (545757/16777216:ℚ) (43854954756,43854954760) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (15966243/16777216:ℚ) (9244769906266,9244769906274) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw157,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (533/16384:ℚ) (43859412494,43859412498) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33552361/33554432:ℚ) (9999021769140,9999021769143) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (530455/33554432:ℚ) (13974037660,13974037664) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1093655/33554432:ℚ) (43991373495,43991373500) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (31932393/33554432:ℚ) (9244727232110,9244727232118) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw212,pw167,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (32767/32768:ℚ) (9999516312146,9999516312149) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (519/32768:ℚ) (14015855924,14015855928) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1067/32768:ℚ) (43924641945,43924641949) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (31183/32768:ℚ) (9244267915952,9244267915960) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw212,pw207,![pw217,pw218,pw219,pw220]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (133/4096:ℚ) (533/16384:ℚ) pw181.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((133/4096:ℚ):ℝ) ((533/16384:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(133/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (8192/129:ℚ) (56005373841952,56005373844434) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (129/8192:ℚ) (259/16384:ℚ) pw221.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((129/8192:ℚ):ℝ) ((259/16384:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(129/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000100011000 : Fin 3 → ℚ := ![(329/1024:ℚ), (255/512:ℚ), (-2016823/2097152:ℚ)]

private def mixed_110000000010100000000100011000 : ℚ := (-16:ℚ)

private def form_110000000010100000000100011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000100011000 mixed_110000000010100000000100011000

private theorem check_110000000010100000000100011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000100011000) (cross:=mixed_110000000010100000000100011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000100011000) (ps:=profiles) box_110000000010100000000100011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_110000000010100000000100011001 : RayRectangle := box_11000000001010000000010001100.half false true

private def pw222 := cornerPower qLo qHi (16777181/16777216:ℚ) (9999966935124,9999966935127) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (265251/16777216:ℚ) (13976000123,13976000127) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (546851/16777216:ℚ) (43994369962,43994369967) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (15965149/16777216:ℚ) (9243765935698,9243765935706) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw172,pw207,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower (2-qHi) (2-qLo) (16384/533:ℚ) (41442721798613,41442721800130) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (533/16384:ℚ) (267/8192:ℚ) pw226.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((533/16384:ℚ):ℝ) ((267/8192:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(533/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000100011001 : Fin 3 → ℚ := ![(329/1024:ℚ), (255/512:ℚ), (-2016823/2097152:ℚ)]

private def mixed_110000000010100000000100011001 : ℚ := (-16:ℚ)

private def form_110000000010100000000100011001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000100011001 mixed_110000000010100000000100011001

private theorem check_110000000010100000000100011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000100011001) (cross:=mixed_110000000010100000000100011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000100011001) (ps:=profiles) box_110000000010100000000100011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt34 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_11000000001010000000010001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010001100 :=
  adaptiveCornerCheck_split box_11000000001010000000010001100 false check_110000000010100000000100011000 check_110000000010100000000100011001

private def box_11000000001010000000010001101 : RayRectangle := box_1100000000101000000001000110.half true true

private def box_110000000010100000000100011010 : RayRectangle := box_11000000001010000000010001101.half false false

private def box_1100000000101000000001000110100 : RayRectangle := box_110000000010100000000100011010.half true false

private def pw227 := cornerPower qLo qHi (33552977/33554432:ℚ) (9999312731267,9999312731270) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (532911/33554432:ℚ) (14076722908,14076722912) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1090991/33554432:ℚ) (43821654378,43821654382) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (31931985/33554432:ℚ) (9244540017314,9244540017322) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw157,pw218,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (33553931/33554432:ℚ) (9999763350859,9999763350862) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (531957/33554432:ℚ) (14036803258,14036803261) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1092085/33554432:ℚ) (43891322042,43891322047) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (31930891/33554432:ℚ) (9244038031607,9244038031615) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw212,pw218,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (1/65536:ℚ) (232304,232307) (by decide +kernel)

private def pw236 := cornerPower (2-qHi) (2-qLo) (16384/259:ℚ) (55915525837560,55915525840036) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (259/16384:ℚ) (519/32768:ℚ) pw236.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((259/16384:ℚ):ℝ) ((519/32768:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(259/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000001000110100 : Fin 3 → ℚ := ![(35/512:ℚ), (-11/512:ℚ), (-3999199/4194304:ℚ)]

private def mixed_1100000000101000000001000110100 : ℚ := (0:ℚ)

private def form_1100000000101000000001000110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000001000110100 mixed_1100000000101000000001000110100

private theorem check_1100000000101000000001000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000001000110100) (cross:=mixed_1100000000101000000001000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000001000110100) (ps:=profiles) box_1100000000101000000001000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_1100000000101000000001000110101 : RayRectangle := box_110000000010100000000100011010.half true true

private theorem check_1100000000101000000001000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000110101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101000000001000110101) (main:=2) ![⟨(43794218827,43794218832),
    (1346723561616,1346723561668),
    (1348203779214,1348203779266)⟩,⟨(14037263309,14037263312),
    (884916314027,884916314069),
    (885913300678,885913300720)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244502849837,9244502849845),
    (9713962371221,9713962371229),
    (9714509051063,9714509051071)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100000000100011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100011010 :=
  adaptiveCornerCheck_split box_110000000010100000000100011010 true check_1100000000101000000001000110100 check_1100000000101000000001000110101

private def box_110000000010100000000100011011 : RayRectangle := box_11000000001010000000010001101.half false true

private theorem check_110000000010100000000100011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100011011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000100011011) (main:=2) ![⟨(43924641945,43924641949),
    (1348203779214,1348203779266),
    (1349682844640,1349682844692)⟩,⟨(14015855924,14015855928),
    (883918529779,883918529821),
    (885913300678,885913300720)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9713597905866,9713597905874),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000010001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010001101 :=
  adaptiveCornerCheck_split box_11000000001010000000010001101 false check_110000000010100000000100011010 check_110000000010100000000100011011

private theorem check_1100000000101000000001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000110 :=
  adaptiveCornerCheck_split box_1100000000101000000001000110 true check_11000000001010000000010001100 check_11000000001010000000010001101

private def box_1100000000101000000001000111 : RayRectangle := box_110000000010100000000100011.half false true

private theorem check_1100000000101000000001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101000000001000111) (main:=2) ![⟨(44120544866,44120544871),
    (1349682844640,1349682844692),
    (1352637531174,1352637531227)⟩,⟨(13973077343,13973077347),
    (881920559766,881920559808),
    (885913300678,885913300720)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9712868946045,9712868946053),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100011 :=
  adaptiveCornerCheck_split box_110000000010100000000100011 false check_1100000000101000000001000110 check_1100000000101000000001000111

private theorem check_11000000001010000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010001 :=
  adaptiveCornerCheck_split box_11000000001010000000010001 true check_110000000010100000000100010 check_110000000010100000000100011

private theorem check_1100000000101000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001000 :=
  adaptiveCornerCheck_split box_1100000000101000000001000 false check_11000000001010000000010000 check_11000000001010000000010001

private def box_1100000000101000000001001 : RayRectangle := box_110000000010100000000100.half true true

private def box_11000000001010000000010010 : RayRectangle := box_1100000000101000000001001.half false false

private def box_110000000010100000000100100 : RayRectangle := box_11000000001010000000010010.half true false

private def box_1100000000101000000001001000 : RayRectangle := box_110000000010100000000100100.half false false

private def pw237 := cornerPower qLo qHi (131/8192:ℚ) (14230471703,14230471707) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2096985/2097152:ℚ) (9998737895140,9998737895143) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (33703/2097152:ℚ) (14342951661,14342951664) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (67751/2097152:ℚ) (43378436540,43378436544) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1995865/2097152:ℚ) (9245391213511,9245391213519) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw26,pw237,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (265/8192:ℚ) (43468787752,43468787756) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (33551589/33554432:ℚ) (9998657126210,9998657126213) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (535323/33554432:ℚ) (14177838319,14177838323) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1088283/33554432:ℚ) (43649380377,43649380381) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (31933669/33554432:ℚ) (9245312746236,9245312746244) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw242,pw152,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (8388419/8388608:ℚ) (9999642901492,9999642901495) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (134333/8388608:ℚ) (14262262963,14262262967) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (271549/8388608:ℚ) (43516783299,43516783303) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (7982915/8388608:ℚ) (9244390888883,9244390888891) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw242,pw237,![pw247,pw248,pw249,pw250]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (33/1024:ℚ) (265/8192:ℚ) pw166.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((33/1024:ℚ):ℝ) ((265/8192:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(33/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (4096/65:ℚ) (55826167378171,55826167380640) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (65/4096:ℚ) (131/8192:ℚ) pw251.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((65/4096:ℚ):ℝ) ((131/8192:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(65/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000001001000 : Fin 3 → ℚ := ![(197/1024:ℚ), (491/2048:ℚ), (-16064753/16777216:ℚ)]

private def mixed_1100000000101000000001001000 : ℚ := (-8:ℚ)

private def form_1100000000101000000001001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000001001000 mixed_1100000000101000000001001000

private theorem check_1100000000101000000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000001001000) (cross:=mixed_1100000000101000000001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000001001000) (ps:=profiles) box_1100000000101000000001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1100000000101000000001001001 : RayRectangle := box_110000000010100000000100100.half false true

private def box_11000000001010000000010010010 : RayRectangle := box_1100000000101000000001001001.half true false

private def box_110000000010100000000100100100 : RayRectangle := box_11000000001010000000010010010.half false false

private def pw252 := cornerPower qLo qHi (261/16384:ℚ) (14144480971,14144480975) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (4194079/4194304:ℚ) (9999149773197,9999149773200) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (67041/4194304:ℚ) (14220048529,14220048533) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (135905/4194304:ℚ) (43583094994,43583094999) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (3991583/4194304:ℚ) (9244851583887,9244851583895) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw242,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (531/16384:ℚ) (43598852675,43598852679) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1048517/1048576:ℚ) (9999108207238,9999108207241) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (16699/1048576:ℚ) (14137771048,14137771052) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (34043/1048576:ℚ) (43718883277,43718883282) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (997893/1048576:ℚ) (9244811203906,9244811203914) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw257,pw152,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (33553589/33554432:ℚ) (9999601807125,9999601807128) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (535371/33554432:ℚ) (14179853276,14179853279) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1088331/33554432:ℚ) (43652431797,43652431802) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (31931573/33554432:ℚ) (9244350968499,9244350968507) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw257,pw252,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower (2-qHi) (2-qLo) (8192/265:ℚ) (41539921189914,41539921191437) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (265/8192:ℚ) (531/16384:ℚ) pw266.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((265/8192:ℚ):ℝ) ((531/16384:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw266 (B:=(265/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (65/4096:ℚ) (261/16384:ℚ) pw251.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((65/4096:ℚ):ℝ) ((261/16384:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(65/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000100100100 : Fin 3 → ℚ := ![(589/1024:ℚ), (1041/1024:ℚ), (-16272643/16777216:ℚ)]

private def mixed_110000000010100000000100100100 : ℚ := (-32:ℚ)

private def form_110000000010100000000100100100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000100100100 mixed_110000000010100000000100100100

private theorem check_110000000010100000000100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000100100100) (cross:=mixed_110000000010100000000100100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000100100100) (ps:=profiles) box_110000000010100000000100100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_110000000010100000000100100101 : RayRectangle := box_11000000001010000000010010010.half false true

private theorem check_110000000010100000000100100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100100101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000100100101) (main:=2) ![⟨(43663938904,43663938908),
    (1345242188782,1345242188834),
    (1346723561616,1346723561668)⟩,⟨(14101557777,14101557780),
    (885913300678,885913300720),
    (887904889857,887904889900)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713962371221,9713962371229),
    (9714691272826,9714691272834)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000010010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010010010 :=
  adaptiveCornerCheck_split box_11000000001010000000010010010 false check_110000000010100000000100100100 check_110000000010100000000100100101

private def box_11000000001010000000010010011 : RayRectangle := box_1100000000101000000001001001.half true true

private theorem check_11000000001010000000010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010010011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000010010011) (main:=2) ![⟨(43598852675,43598852679),
    (1343759657631,1343759657683),
    (1346723561616,1346723561668)⟩,⟨(14187452293,14187452296),
    (887904889857,887904889900),
    (889893314556,889893314598)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244267915952,9244267915960),
    (9713597905866,9713597905874),
    (9714691272826,9714691272834)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001001001 :=
  adaptiveCornerCheck_split box_1100000000101000000001001001 true check_11000000001010000000010010010 check_11000000001010000000010010011

private theorem check_110000000010100000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100100 :=
  adaptiveCornerCheck_split box_110000000010100000000100100 false check_1100000000101000000001001000 check_1100000000101000000001001001

private def box_110000000010100000000100101 : RayRectangle := box_11000000001010000000010010.half true true

private def box_1100000000101000000001001010 : RayRectangle := box_110000000010100000000100101.half false false

private def box_11000000001010000000010010100 : RayRectangle := box_1100000000101000000001001010.half true false

private def box_110000000010100000000100101000 : RayRectangle := box_11000000001010000000010010100.half false false

private def pw267 := cornerPower qLo qHi (263/16384:ℚ) (14316654641,14316654644) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (16776401/16777216:ℚ) (9999230071254,9999230071257) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (270127/16777216:ℚ) (14385384668,14385384671) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (541487/16777216:ℚ) (43312366772,43312366776) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (15966417/16777216:ℚ) (9244929590852,9244929590860) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw26,pw267,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (529/16384:ℚ) (43338866302,43338866307) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (16776359/16777216:ℚ) (9999190394538,9999190394541) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (269145/16777216:ℚ) (14302586311,14302586315) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (542553/16777216:ℚ) (43447589596,43447589601) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (15966375/16777216:ℚ) (9244891046204,9244891046211) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw272,pw237,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (1048555/1048576:ℚ) (9999682578872,9999682578875) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16853/1048576:ℚ) (14344975246,14344975250) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33877/1048576:ℚ) (43381480956,43381480961) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (997867/1048576:ℚ) (9244429432762,9244429432769) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw272,pw267,![pw277,pw278,pw279,pw280]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (33/1024:ℚ) (529/16384:ℚ) pw166.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((33/1024:ℚ):ℝ) ((529/16384:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(33/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw281 := cornerPower (2-qHi) (2-qLo) (8192/131:ℚ) (55648901014132,55648901016589) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (131/8192:ℚ) (263/16384:ℚ) pw281.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((131/8192:ℚ):ℝ) ((263/16384:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(131/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000000100101000 : Fin 3 → ℚ := ![(33/512:ℚ), (-9/512:ℚ), (-3998929/4194304:ℚ)]

private def mixed_110000000010100000000100101000 : ℚ := (0:ℚ)

private def form_110000000010100000000100101000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000000100101000 mixed_110000000010100000000100101000

private theorem check_110000000010100000000100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000000100101000) (cross:=mixed_110000000010100000000100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000000100101000) (ps:=profiles) box_110000000010100000000100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_110000000010100000000100101001 : RayRectangle := box_11000000001010000000010010100.half false true

private theorem check_110000000010100000000100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100101001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000100101001) (main:=2) ![⟨(43403809086,43403809090),
    (1342275965070,1342275965122),
    (1343759657631,1343759657683)⟩,⟨(14273539165,14273539169),
    (889893314556,889893314598),
    (891878591849,891878591892)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713962371221,9713962371229),
    (9714691272826,9714691272834)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010010100 :=
  adaptiveCornerCheck_split box_11000000001010000000010010100 false check_110000000010100000000100101000 check_110000000010100000000100101001

private def box_11000000001010000000010010101 : RayRectangle := box_1100000000101000000001001010.half true true

private theorem check_11000000001010000000010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010010101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000010010101) (main:=2) ![⟨(43338866302,43338866307),
    (1340791107991,1340791108043),
    (1343759657631,1343759657683)⟩,⟨(14359818091,14359818095),
    (891878591849,891878591892),
    (893860738660,893860738702)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244267915952,9244267915960),
    (9713597905866,9713597905874),
    (9714691272826,9714691272834)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001001010 :=
  adaptiveCornerCheck_split box_1100000000101000000001001010 true check_11000000001010000000010010100 check_11000000001010000000010010101

private def box_1100000000101000000001001011 : RayRectangle := box_110000000010100000000100101.half false true

private theorem check_1100000000101000000001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001001011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101000000001001011) (main:=2) ![⟨(43598852675,43598852679),
    (1343759657631,1343759657683),
    (1346723561616,1346723561668)⟩,⟨(14316654641,14316654644),
    (889893314556,889893314598),
    (893860738660,893860738702)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9712868946045,9712868946053),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100101 :=
  adaptiveCornerCheck_split box_110000000010100000000100101 false check_1100000000101000000001001010 check_1100000000101000000001001011

private theorem check_11000000001010000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010010 :=
  adaptiveCornerCheck_split box_11000000001010000000010010 true check_110000000010100000000100100 check_110000000010100000000100101

private def box_11000000001010000000010011 : RayRectangle := box_1100000000101000000001001.half false true

private theorem check_11000000001010000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000010011) (main:=2) ![⟨(43989907166,43989907171),
    (1346723561616,1346723561668),
    (1352637531174,1352637531227)⟩,⟨(14230471703,14230471707),
    (885913300678,885913300720),
    (893860738660,893860738702)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9240979072934,9240979072942),
    (9711410909941,9711410909949),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001001 :=
  adaptiveCornerCheck_split box_1100000000101000000001001 false check_11000000001010000000010010 check_11000000001010000000010011

private theorem check_110000000010100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000100 :=
  adaptiveCornerCheck_split box_110000000010100000000100 true check_1100000000101000000001000 check_1100000000101000000001001

private def box_110000000010100000000101 : RayRectangle := box_11000000001010000000010.half false true

private theorem check_110000000010100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000000101) (main:=2) ![⟨(44775874891,44775874896),
    (1352637531174,1352637531227),
    (1364410794181,1364410794234)⟩,⟨(14058682749,14058682752),
    (877914951986,877914952028),
    (893860738660,893860738702)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9708494371681,9708494371689),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000010 :=
  adaptiveCornerCheck_split box_11000000001010000000010 false check_110000000010100000000100 check_110000000010100000000101

private def box_11000000001010000000011 : RayRectangle := box_1100000000101000000001.half true true

private theorem check_11000000001010000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000011) (main:=2) ![⟨(44251325481,44251325486),
    (1340791107991,1340791108043),
    (1364410794181,1364410794234)⟩,⟨(14750441826,14750441830),
    (893860738660,893860738702),
    (909607196120,909607196163)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9705577211643,9705577211652),
    (9714326826874,9714326826882)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000001 :=
  adaptiveCornerCheck_split box_1100000000101000000001 true check_11000000001010000000010 check_11000000001010000000011

private theorem check_110000000010100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000000 :=
  adaptiveCornerCheck_split box_110000000010100000000 false check_1100000000101000000000 check_1100000000101000000001

private def box_110000000010100000001 : RayRectangle := box_11000000001010000000.half true true

private def box_1100000000101000000010 : RayRectangle := box_110000000010100000001.half false false

private def box_11000000001010000000100 : RayRectangle := box_1100000000101000000010.half true false

private def box_110000000010100000001000 : RayRectangle := box_11000000001010000000100.half false false

private def box_1100000000101000000010000 : RayRectangle := box_110000000010100000001000.half true false

private def box_11000000001010000000100000 : RayRectangle := box_1100000000101000000010000.half false false

private def box_110000000010100000001000000 : RayRectangle := box_11000000001010000000100000.half true false

private def pw282 := cornerPower qLo qHi (137/8192:ℚ) (15277266762,15277266765) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (33548701/33554432:ℚ) (9997293065094,9997293065097) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (566883/33554432:ℚ) (15525298963,15525298967) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1054307/33554432:ℚ) (41509319410,41509319415) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (31938973/33554432:ℚ) (9247746722794,9247746722802) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw282,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (16776297/16777216:ℚ) (9999131824252,9999131824255) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (281495/16777216:ℚ) (15356653016,15356653020) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (529303/16777216:ℚ) (41777904750,41777904754) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (15967337/16777216:ℚ) (9245773917076,9245773917084) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw52,pw282,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower (2-qHi) (2-qLo) (1024/17:ℚ) (54790456989898,54790456992295) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (17/1024:ℚ) (137/8192:ℚ) pw291.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((17/1024:ℚ):ℝ) ((137/8192:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(17/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100000001000000 : Fin 3 → ℚ := ![(751/4096:ℚ), (507/2048:ℚ), (-1003879/1048576:ℚ)]

private def mixed_110000000010100000001000000 : ℚ := (-8:ℚ)

private def form_110000000010100000001000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000001000000 mixed_110000000010100000001000000

private theorem check_110000000010100000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000001000000) (cross:=mixed_110000000010100000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000001000000) (ps:=profiles) box_110000000010100000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt55 pt10 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap4Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_110000000010100000001000001 : RayRectangle := box_11000000001010000000100000.half true true

private def box_1100000000101000000010000010 : RayRectangle := box_110000000010100000001000001.half false false

private def pw292 := cornerPower qLo qHi (69/4096:ℚ) (15454387471,15454387474) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (33550751/33554432:ℚ) (9998261314699,9998261314702) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (568929/33554432:ℚ) (15614204568,15614204572) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1052257/33554432:ℚ) (41381468373,41381468378) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (31936927/33554432:ℚ) (9246807796583,9246807796591) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw292,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (257/8192:ℚ) (41407338661,41407338665) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (4193831/4194304:ℚ) (9998212665234,9998212665238) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (70617/4194304:ℚ) (15440869353,15440869357) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (132057/4194304:ℚ) (41643500925,41643500930) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (3992103/4194304:ℚ) (9246760529967,9246760529975) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw297,pw282,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (33552701/33554432:ℚ) (9999182364733,9999182364736) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (566979/33554432:ℚ) (15529466297,15529466301) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (1054403/33554432:ℚ) (41515310148,41515310153) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (31934781/33554432:ℚ) (9245823017357,9245823017365) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw297,pw292,![pw302,pw303,pw304,pw305]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (257/8192:ℚ) pw21.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((257/8192:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw306 := cornerPower (2-qHi) (2-qLo) (8192/137:ℚ) (54624115163782,54624115166167) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (137/8192:ℚ) (69/4096:ℚ) pw306.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((137/8192:ℚ):ℝ) ((69/4096:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(137/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000000010000010 : Fin 3 → ℚ := ![(1/4:ℚ), (383/1024:ℚ), (-16097419/16777216:ℚ)]

private def mixed_1100000000101000000010000010 : ℚ := (-12:ℚ)

private def form_1100000000101000000010000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000000010000010 mixed_1100000000101000000010000010

private theorem check_1100000000101000000010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000000010000010) (cross:=mixed_1100000000101000000010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000000010000010) (ps:=profiles) box_1100000000101000000010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1100000000101000000010000011 : RayRectangle := box_110000000010100000001000001.half false true

private def box_11000000001010000000100000110 : RayRectangle := box_1100000000101000000010000011.half true false

private def pw307 := cornerPower qLo qHi (275/16384:ℚ) (15365732926,15365732930) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (33551675/33554432:ℚ) (9998697746812,9998697746815) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (565957/33554432:ℚ) (15485122757,15485122760) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1055429/33554432:ℚ) (41579356084,41579356088) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (31935803/33554432:ℚ) (9246291998721,9246291998729) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw297,pw307,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (16776811/16777216:ℚ) (9999617394636,9999617394639) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (282005/16777216:ℚ) (15400773988,15400773991) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (528789/16777216:ℚ) (41713621026,41713621031) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (15966827/16777216:ℚ) (9245305863154,9245305863162) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw52,pw307,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower (2-qHi) (2-qLo) (8192/257:ℚ) (42071786989813,42071786991369) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (257/8192:ℚ) (129/4096:ℚ) pw316.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((257/8192:ℚ):ℝ) ((129/4096:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(257/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (137/8192:ℚ) (275/16384:ℚ) pw306.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((137/8192:ℚ):ℝ) ((275/16384:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(137/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000100000110 : Fin 3 → ℚ := ![(47/256:ℚ), (127/512:ℚ), (-8031165/8388608:ℚ)]

private def mixed_11000000001010000000100000110 : ℚ := (-8:ℚ)

private def form_11000000001010000000100000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000100000110 mixed_11000000001010000000100000110

private theorem check_11000000001010000000100000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000100000110) (cross:=mixed_11000000001010000000100000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000100000110) (ps:=profiles) box_11000000001010000000100000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt56 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_11000000001010000000100000111 : RayRectangle := box_1100000000101000000010000011.half true true

private theorem check_11000000001010000000100000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100000111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000100000111) (main:=2) ![⟨(41535094330,41535094334),
    (1319879059615,1319879059667),
    (1322880839650,1322880839701)⟩,⟨(15410036669,15410036672),
    (915462430128,915462430171),
    (917408276600,917408276643)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000010000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010000011 :=
  adaptiveCornerCheck_split box_1100000000101000000010000011 true check_11000000001010000000100000110 check_11000000001010000000100000111

private theorem check_110000000010100000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000001 :=
  adaptiveCornerCheck_split box_110000000010100000001000001 false check_1100000000101000000010000010 check_1100000000101000000010000011

private theorem check_11000000001010000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100000 :=
  adaptiveCornerCheck_split box_11000000001010000000100000 true check_110000000010100000001000000 check_110000000010100000001000001

private def box_11000000001010000000100001 : RayRectangle := box_1100000000101000000010000.half false true

private def box_110000000010100000001000010 : RayRectangle := box_11000000001010000000100001.half true false

private def box_1100000000101000000010000100 : RayRectangle := box_110000000010100000001000010.half false false

private def box_11000000001010000000100001000 : RayRectangle := box_1100000000101000000010000100.half true false

private def pw317 := cornerPower qLo qHi (273/16384:ℚ) (15188989263,15188989266) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (16775783/16777216:ℚ) (9998646262571,9998646262574) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (280985/16777216:ℚ) (15312578779,15312578783) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (529817/16777216:ℚ) (41842225000,41842225005) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (15967847/16777216:ℚ) (9246241979743,9246241979751) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw52,pw317,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (8388377/8388608:ℚ) (9999563546908,9999563546911) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (140007/8388608:ℚ) (15228794211,15228794215) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (265447/8388608:ℚ) (41977115585,41977115589) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (7983385/8388608:ℚ) (9245253551788,9245253551796) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw73,pw317,![pw322,pw323,pw324,pw325]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (17/1024:ℚ) (273/16384:ℚ) pw291.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((17/1024:ℚ):ℝ) ((273/16384:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(17/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000100001000 : Fin 3 → ℚ := ![(379/2048:ℚ), (253/1024:ℚ), (-16062831/16777216:ℚ)]

private def mixed_11000000001010000000100001000 : ℚ := (-8:ℚ)

private def form_11000000001010000000100001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000100001000 mixed_11000000001010000000100001000

private theorem check_11000000001010000000100001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000100001000) (cross:=mixed_11000000001010000000100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000100001000) (ps:=profiles) box_11000000001010000000100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt62 pt14 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap8Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_11000000001010000000100001001 : RayRectangle := box_1100000000101000000010000100.half true true

private theorem check_11000000001010000000100001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000100001001) (main:=2) ![⟨(41791041132,41791041137),
    (1322880839650,1322880839701),
    (1325877794670,1325877794722)⟩,⟨(15233104411,15233104415),
    (911561905144,911561905187),
    (913513644705,913513644748)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010000100 :=
  adaptiveCornerCheck_split box_1100000000101000000010000100 true check_11000000001010000000100001000 check_11000000001010000000100001001

private def box_1100000000101000000010000101 : RayRectangle := box_110000000010100000001000010.half false true

private theorem check_1100000000101000000010000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010000101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101000000010000101) (main:=2) ![⟨(42047567776,42047567781),
    (1325877794670,1325877794722),
    (1328869951017,1328869951069)⟩,⟨(15188989263,15188989266),
    (909607196120,909607196163),
    (913513644705,913513644748)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713597905866,9713597905874),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000010 :=
  adaptiveCornerCheck_split box_110000000010100000001000010 false check_1100000000101000000010000100 check_1100000000101000000010000101

private def box_110000000010100000001000011 : RayRectangle := box_11000000001010000000100001.half true true

private theorem check_110000000010100000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000001000011) (main:=2) ![⟨(41919232032,41919232037),
    (1322880839650,1322880839701),
    (1328869951017,1328869951069)⟩,⟨(15365732926,15365732930),
    (913513644705,913513644748),
    (917408276600,917408276643)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9712868946045,9712868946053),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100001 :=
  adaptiveCornerCheck_split box_11000000001010000000100001 true check_110000000010100000001000010 check_110000000010100000001000011

private theorem check_1100000000101000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010000 :=
  adaptiveCornerCheck_split box_1100000000101000000010000 false check_11000000001010000000100000 check_11000000001010000000100001

private def box_1100000000101000000010001 : RayRectangle := box_110000000010100000001000.half true true

private def box_11000000001010000000100010 : RayRectangle := box_1100000000101000000010001.half false false

private def box_110000000010100000001000100 : RayRectangle := box_11000000001010000000100010.half true false

private def box_1100000000101000000010001000 : RayRectangle := box_110000000010100000001000100.half false false

private def box_11000000001010000000100010000 : RayRectangle := box_1100000000101000000010001000.half true false

private def pw326 := cornerPower qLo qHi (277/16384:ℚ) (15543230112,15543230115) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (33551775/33554432:ℚ) (9998744980146,9998744980149) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (569953/33554432:ℚ) (15658771142,15658771146) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1051233/33554432:ℚ) (41317659750,41317659755) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (31935903/33554432:ℚ) (9246337887780,9246337887788) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw326,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (16776863/16777216:ℚ) (9999666518973,9999666518976) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (284001/16777216:ℚ) (15573900076,15573900080) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (526689/16777216:ℚ) (41451363027,41451363032) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (15966879/16777216:ℚ) (9245353585898,9245353585906) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw297,pw326,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower (2-qHi) (2-qLo) (4096/69:ℚ) (54459482622625,54459482624999) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (69/4096:ℚ) (277/16384:ℚ) pw335.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((69/4096:ℚ):ℝ) ((277/16384:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw335 (B:=(69/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000000100010000 : Fin 3 → ℚ := ![(187/1024:ℚ), (1/4:ℚ), (-16062367/16777216:ℚ)]

private def mixed_11000000001010000000100010000 : ℚ := (-8:ℚ)

private def form_11000000001010000000100010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000000100010000 mixed_11000000001010000000100010000

private theorem check_11000000001010000000100010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000000100010000) (cross:=mixed_11000000001010000000100010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000000100010000) (ps:=profiles) box_11000000001010000000100010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt64 pt59 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap39Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_11000000001010000000100010001 : RayRectangle := box_1100000000101000000010001000.half true true

private theorem check_11000000001010000000100010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100010001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001010000000100010001) (main:=2) ![⟨(41279728303,41279728307),
    (1316872427980,1316872428031),
    (1319879059615,1319879059667)⟩,⟨(15587721880,15587721884),
    (919351199180,919351199223),
    (921291212792,921291212835)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101000000010001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010001000 :=
  adaptiveCornerCheck_split box_1100000000101000000010001000 true check_11000000001010000000100010000 check_11000000001010000000100010001

private def box_1100000000101000000010001001 : RayRectangle := box_110000000010100000001000100.half false true

private theorem check_1100000000101000000010001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010001001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101000000010001001) (main:=2) ![⟨(41535094330,41535094334),
    (1319879059615,1319879059667),
    (1322880839650,1322880839701)⟩,⟨(15543230112,15543230115),
    (917408276600,917408276643),
    (921291212792,921291212835)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713597905866,9713597905874),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000100 :=
  adaptiveCornerCheck_split box_110000000010100000001000100 false check_1100000000101000000010001000 check_1100000000101000000010001001

private def box_110000000010100000001000101 : RayRectangle := box_11000000001010000000100010.half true true

private theorem check_110000000010100000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100000001000101) (main:=2) ![⟨(41407338661,41407338665),
    (1316872427980,1316872428031),
    (1322880839650,1322880839701)⟩,⟨(15721478556,15721478560),
    (921291212792,921291212835),
    (925162572169,925162572212)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9712868946045,9712868946053),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100010 :=
  adaptiveCornerCheck_split box_11000000001010000000100010 true check_110000000010100000001000100 check_110000000010100000001000101

private def box_11000000001010000000100011 : RayRectangle := box_1100000000101000000010001.half false true

private theorem check_11000000001010000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001010000000100011) (main:=2) ![(4147/1048576:ℚ), (1523/1048576:ℚ), (1:ℚ)] ![(139/32768:ℚ), (1669/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010001 :=
  adaptiveCornerCheck_split box_1100000000101000000010001 false check_11000000001010000000100010 check_11000000001010000000100011

private theorem check_110000000010100000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001000 :=
  adaptiveCornerCheck_split box_110000000010100000001000 true check_1100000000101000000010000 check_1100000000101000000010001

private def box_110000000010100000001001 : RayRectangle := box_11000000001010000000100.half false true

private theorem check_110000000010100000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010100000001001) (main:=2) ![(2099/524288:ℚ), (93/65536:ℚ), (1:ℚ)] ![(4557/1048576:ℚ), (1669/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000100 :=
  adaptiveCornerCheck_split box_11000000001010000000100 false check_110000000010100000001000 check_110000000010100000001001

private def box_11000000001010000000101 : RayRectangle := box_1100000000101000000010.half true true

private theorem check_11000000001010000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001010000000101) (main:=2) ![(1/256:ℚ), (1559/1048576:ℚ), (1:ℚ)] ![(4557/1048576:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000010 :=
  adaptiveCornerCheck_split box_1100000000101000000010 true check_11000000001010000000100 check_11000000001010000000101

private def box_1100000000101000000011 : RayRectangle := box_110000000010100000001.half false true

private theorem check_1100000000101000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000101000000011) (main:=2) ![(2151/524288:ℚ), (93/65536:ℚ), (1:ℚ)] ![(4777/1048576:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000001 :=
  adaptiveCornerCheck_split box_110000000010100000001 false check_1100000000101000000010 check_1100000000101000000011

private theorem check_11000000001010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000000 :=
  adaptiveCornerCheck_split box_11000000001010000000 true check_110000000010100000000 check_110000000010100000001

private def box_11000000001010000001 : RayRectangle := box_1100000000101000000.half false true

private theorem check_11000000001010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001010000001) (main:=2) ![(4513/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000000 :=
  adaptiveCornerCheck_split box_1100000000101000000 false check_11000000001010000000 check_11000000001010000001

private def box_1100000000101000001 : RayRectangle := box_110000000010100000.half true true

private theorem check_1100000000101000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000101000001) (main:=2) ![(1/256:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000 :=
  adaptiveCornerCheck_split box_110000000010100000 true check_1100000000101000000 check_1100000000101000001

private def box_110000000010100001 : RayRectangle := box_11000000001010000.half false true

private theorem check_110000000010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010100001) (main:=2) ![(4945/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000 :=
  adaptiveCornerCheck_split box_11000000001010000 false check_110000000010100000 check_110000000010100001

private def box_11000000001010001 : RayRectangle := box_1100000000101000.half true true

private theorem check_11000000001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001010001) (main:=2) ![(1/256:ℚ), (965/524288:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000 :=
  adaptiveCornerCheck_split box_1100000000101000 true check_11000000001010000 check_11000000001010001

private def box_1100000000101001 : RayRectangle := box_110000000010100.half false true

private theorem check_1100000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000101001) (main:=2) ![(5853/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100 :=
  adaptiveCornerCheck_split box_110000000010100 false check_1100000000101000 check_1100000000101001

private def box_110000000010101 : RayRectangle := box_11000000001010.half true true

private theorem check_110000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010101) (main:=2) ![(1/256:ℚ), (323/131072:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_split box_11000000001010 true check_110000000010100 check_110000000010101

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001011) (main:=2) ![(1959/262144:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) (hy : ((1/64:ℚ):ℝ)≤y ∧ y≤((1/32:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_1100000000101.horizontal.Contains x := hx
  have hY : box_1100000000101.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1100000000101 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG0RationalPack440Bin5P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG0RationalPack440Bin5P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def box_11000000001001000 : RayRectangle := ⟨⟨(1/32:ℚ),(5/128:ℚ)⟩,⟨(1/128:ℚ),(3/256:ℚ)⟩⟩

private def box_110000000010010000 : RayRectangle := box_11000000001001000.half false false

private def pw0 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33282693/33554432:ℚ) (9871946927256,9871946927260) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (533883/33554432:ℚ) (14117438776,14117438780) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1320315/33554432:ℚ) (59294312692,59294312697) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (31971973/33554432:ℚ) (9262895553602,9262895553609) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33419711/33554432:ℚ) (9936438546943,9936438546946) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (527937/33554432:ℚ) (13869048539,13869048542) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1183297/33554432:ℚ) (49841890925,49841890930) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (31977919/33554432:ℚ) (9265626070369,9265626070377) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16701933/16777216:ℚ) (9928972700321,9928972700324) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (206355/16777216:ℚ) (9387616975,9387616979) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (665107/16777216:ℚ) (60000461322,60000461328) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (15981037/16777216:ℚ) (9258350402627,9258350402634) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (33520671/33554432:ℚ) (9984057495057,9984057495060) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (426977/33554432:ℚ) (9907146817,9907146821) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1213409/33554432:ℚ) (51867094091,51867094096) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (31947807/33554432:ℚ) (9251801121892,9251801121899) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_110000000010010000 : Fin 3 → ℚ := ![(-96063/65536:ℚ), (-116593/32768:ℚ), (-14938649/16777216:ℚ)]

private def mixed_110000000010010000 : ℚ := (20213/256:ℚ)

private def form_110000000010010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010000 mixed_110000000010010000

private theorem check_110000000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010000) (cross:=mixed_110000000010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010000) (ps:=profiles) box_110000000010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_110000000010010001 : RayRectangle := box_11000000001001000.half false true

private def box_1100000000100100010 : RayRectangle := box_110000000010010001.half true false

private def pw26 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (33472239/33554432:ℚ) (9961203498294,9961203498297) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (409873/33554432:ℚ) (9285543285,9285543288) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1261841/33554432:ℚ) (55186416510,55186416515) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (31964911/33554432:ℚ) (9259652934210,9259652934218) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw11,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4187605/4194304:ℚ) (9974697344902,9974697344905) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (39467/4194304:ℚ) (6140321543,6140321547) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (170539/4194304:ℚ) (62456377329,62456377334) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3990997/4194304:ℚ) (9242700522830,9242700522838) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw31,pw1,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (524045/524288:ℚ) (9992654921080,9992654921083) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5363/524288:ℚ) (7009187347,7009187351) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (20723/524288:ℚ) (59718887715,59718887720) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (498445/524288:ℚ) (9230087865802,9230087865810) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw26,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (5/128:ℚ) pw40.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100010 : Fin 3 → ℚ := ![(-76385/32768:ℚ), (-154301/16384:ℚ), (-3597101/4194304:ℚ)]

private def mixed_1100000000100100010 : ℚ := (30333/128:ℚ)

private def form_1100000000100100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100010 mixed_1100000000100100010

private theorem check_1100000000100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100010) (cross:=mixed_1100000000100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100010) (ps:=profiles) box_1100000000100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1100000000100100011 : RayRectangle := box_110000000010010001.half true true

private def box_11000000001001000110 : RayRectangle := box_1100000000100100011.half false false

private def pw42 := cornerPower qLo qHi (19/512:ℚ) (54036251293,54036251298) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8378029/8388608:ℚ) (9980019172967,9980019172970) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (92499/8388608:ℚ) (7894999729,7894999733) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (321875/8388608:ℚ) (56975598072,56975598077) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7984813/8388608:ℚ) (9247874760913,9247874760921) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw42,pw26,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (33548759/33554432:ℚ) (9997320458997,9997320459000) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (398889/33554432:ℚ) (8894245635,8894245638) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1250857/33554432:ℚ) (54426967493,54426967498) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31910359/33554432:ℚ) (9234618718339,9234618718347) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw6,![pw47,pw48,pw49,pw50]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (19/512:ℚ) pw40.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((19/512:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw51.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000110 : Fin 3 → ℚ := ![(-33027/16384:ℚ), (-113933/16384:ℚ), (-14674067/16777216:ℚ)]

private def mixed_11000000001001000110 : ℚ := (11789/64:ℚ)

private def form_11000000001001000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000110 mixed_11000000001001000110

private theorem check_11000000001001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000110) (cross:=mixed_11000000001001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000110) (ps:=profiles) box_11000000001001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000000001001000111 : RayRectangle := box_1100000000100100011.half false true

private def box_110000000010010001110 : RayRectangle := box_11000000001001000111.half true false

private def box_1100000000100100011100 : RayRectangle := box_110000000010010001110.half false false

private def pw52 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33530523/33554432:ℚ) (9988708803013,9988708803016) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (384357/33554432:ℚ) (8386173794,8386173797) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1269093/33554432:ℚ) (55689955584,55689955589) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31924891/33554432:ℚ) (9241285089626,9241285089634) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw52,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (39/1024:ℚ) (56307363301,56307363306) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16762791/16777216:ℚ) (9986375967319,9986375967322) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (178265/16777216:ℚ) (7444451722,7444451725) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (653401/16777216:ℚ) (58335348462,58335348467) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15959975/16777216:ℚ) (9239018269132,9239018269140) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw57,pw26,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (33544159/33554432:ℚ) (9995147925109,9995147925112) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (370721/33554432:ℚ) (7919533305,7919533309) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1288225/33554432:ℚ) (57026457347,57026457352) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (31905759/33554432:ℚ) (9232508896466,9232508896474) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw57,pw52,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (512/19:ℚ) (39239000164545,39239000165926) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (39/1024:ℚ) pw67.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((39/1024:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw51.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011100 : Fin 3 → ℚ := ![(2309/8192:ℚ), (4437/16384:ℚ), (-8051861/8388608:ℚ)]

private def mixed_1100000000100100011100 : ℚ := (-85/8:ℚ)

private def form_1100000000100100011100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011100 mixed_1100000000100100011100

private theorem check_1100000000100100011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011100) (cross:=mixed_1100000000100100011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011100) (ps:=profiles) box_1100000000100100011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1100000000100100011101 : RayRectangle := box_110000000010010001110.half false true

private def box_11000000001001000111010 : RayRectangle := box_1100000000100100011101.half true false

private def pw68 := cornerPower qLo qHi (21/2048:ℚ) (7036135556,7036135560) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8383723/8388608:ℚ) (9990771743083,9990771743086) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (90901/8388608:ℚ) (7679916995,7679916998) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (324373/8388608:ℚ) (57678017797,57678017802) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (7978219/8388608:ℚ) (9235773233139,9235773233147) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw57,pw68,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (33548277/33554432:ℚ) (9997092807056,9997092807059) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (350219/33554432:ℚ) (7236676409,7236676413) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1316875/33554432:ℚ) (59049642130,59049642135) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31893493/33554432:ℚ) (9226883880395,9226883880403) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw31,pw68,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower (2-qHi) (2-qLo) (1024/39:ℚ) (38818244432597,38818244433953) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (5/128:ℚ) pw77.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (21/2048:ℚ) pw51.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((21/2048:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000111010 : Fin 3 → ℚ := ![(2413/8192:ℚ), (2275/8192:ℚ), (-4027851/4194304:ℚ)]

private def mixed_11000000001001000111010 : ℚ := (-87/8:ℚ)

private def form_11000000001001000111010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000111010 mixed_11000000001001000111010

private theorem check_11000000001001000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000111010) (cross:=mixed_11000000001001000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000111010) (ps:=profiles) box_11000000001001000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt6 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11000000001001000111011 : RayRectangle := box_1100000000100100011101.half true true

private def box_110000000010010001110110 : RayRectangle := box_11000000001001000111011.half false false

private def pw79 := cornerPower qLo qHi (79/2048:ℚ) (57455813506,57455813511) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (16770803/16777216:ℚ) (9993942243999,9993942244002) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (178445/16777216:ℚ) (7456369254,7456369258) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (653581/16777216:ℚ) (58360821368,58360821373) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15951603/16777216:ℚ) (9231338022105,9231338022112) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw79,pw68,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (33550915/33554432:ℚ) (9998338776162,9998338776165) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (363965/33554432:ℚ) (7692005710,7692005713) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1297853/33554432:ℚ) (57703454872,57703454877) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31896131/33554432:ℚ) (9228093523510,9228093523518) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw79,pw52,![pw84,pw85,pw86,pw87]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (79/2048:ℚ) pw77.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((79/2048:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (2048/21:ℚ) (66919935408291,66919935411562) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (21/2048:ℚ) (11/1024:ℚ) pw88.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((21/2048:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(21/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001110110 : Fin 3 → ℚ := ![(295/1024:ℚ), (2201/8192:ℚ), (-16108173/16777216:ℚ)]

private def mixed_110000000010010001110110 : ℚ := (-21/2:ℚ)

private def form_110000000010010001110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001110110 mixed_110000000010010001110110

private theorem check_110000000010010001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001110110) (cross:=mixed_110000000010010001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001110110) (ps:=profiles) box_110000000010010001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110000000010010001110111 : RayRectangle := box_11000000001001000111011.half false true

private def box_1100000000100100011101110 : RayRectangle := box_110000000010010001110111.half true false

private def pw89 := cornerPower qLo qHi (43/4096:ℚ) (7303502655,7303502658) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16773133/16777216:ℚ) (9996143018458,9996143018461) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (180211/16777216:ℚ) (7573666087,7573666090) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (651251/16777216:ℚ) (58031406197,58031406202) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15949837/16777216:ℚ) (9229718242416,9229718242424) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw79,pw89,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (33552959/33554432:ℚ) (9999304229083,9999304229086) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (353729/33554432:ℚ) (7351967303,7351967306) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1312193/33554432:ℚ) (58717234454,58717234459) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31889983/33554432:ℚ) (9225274476318,9225274476326) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw31,pw89,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (2048/79:ℚ) (38613547254707,38613547256050) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (79/2048:ℚ) (5/128:ℚ) pw98.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((79/2048:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(79/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (21/2048:ℚ) (43/4096:ℚ) pw88.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((21/2048:ℚ):ℝ) ((43/4096:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(21/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011101110 : Fin 3 → ℚ := ![(2445/8192:ℚ), (587/2048:ℚ), (-16114657/16777216:ℚ)]

private def mixed_1100000000100100011101110 : ℚ := (-11:ℚ)

private def form_1100000000100100011101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011101110 mixed_1100000000100100011101110

private theorem check_1100000000100100011101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011101110) (cross:=mixed_1100000000100100011101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011101110) (ps:=profiles) box_1100000000100100011101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1100000000100100011101111 : RayRectangle := box_110000000010010001110111.half true true

private def box_11000000001001000111011110 : RayRectangle := box_1100000000100100011101111.half false false

private def box_110000000010010001110111100 : RayRectangle := box_11000000001001000111011110.half true false

private def pw100 := cornerPower qLo qHi (87/8192:ℚ) (7438561764,7438561767) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2096787/2097152:ℚ) (9997241583523,9997241583526) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (22637/2097152:ℚ) (7632701152,7632701156) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (81261/2097152:ℚ) (57867238977,57867238982) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1993619/2097152:ℚ) (9228906557625,9228906557633) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw79,pw100,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (159/4096:ℚ) (58033242226,58033242231) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (33549617/33554432:ℚ) (9997725703079,9997725703082) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (357071/33554432:ℚ) (7462363783,7462363786) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1307343/33554432:ℚ) (58373630129,58373630134) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (31894833/33554432:ℚ) (9227498324095,9227498324103) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw105,pw89,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (33551949/33554432:ℚ) (9998827166344,9998827166347) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (358835/33554432:ℚ) (7520878626,7520878629) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1305011/33554432:ℚ) (58208681770,58208681775) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31893069/33554432:ℚ) (9226689462549,9226689462557) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw105,pw100,![pw110,pw111,pw112,pw113]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (79/2048:ℚ) (159/4096:ℚ) pw98.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((79/2048:ℚ):ℝ) ((159/4096:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(79/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (4096/43:ℚ) (66269573620740,66269573623963) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (43/4096:ℚ) (87/8192:ℚ) pw115.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((43/4096:ℚ):ℝ) ((87/8192:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(43/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001110111100 : Fin 3 → ℚ := ![(1261/4096:ℚ), (335/1024:ℚ), (-4030271/4194304:ℚ)]

private def mixed_110000000010010001110111100 : ℚ := (-12:ℚ)

private def form_110000000010010001110111100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001110111100 mixed_110000000010010001110111100

private theorem check_110000000010010001110111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001110111100) (cross:=mixed_110000000010010001110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001110111100) (ps:=profiles) box_110000000010010001110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110000000010010001110111101 : RayRectangle := box_11000000001001000111011110.half true true

private theorem check_110000000010010001110111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110111101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010001110111101) (main:=2) ![⟨(57744261482,57744261487),
    (1489487418515,1489487418570),
    (1494994718021,1494994718076)⟩,⟨(7506433279,7506433282),
    (700421815862,700421815899),
    (705120074066,705120074103)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9228767152266,9228767152274),
    (9707035869413,9707035869421),
    (9709223564520,9709223564528)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001000111011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111011110 :=
  adaptiveCornerCheck_split box_11000000001001000111011110 true check_110000000010010001110111100 check_110000000010010001110111101

private def box_11000000001001000111011111 : RayRectangle := box_1100000000100100011101111.half false true

private theorem check_11000000001001000111011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001000111011111) (main:=2) ![(5795/1048576:ℚ), (715/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (801/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100011101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011101111 :=
  adaptiveCornerCheck_split box_1100000000100100011101111 false check_11000000001001000111011110 check_11000000001001000111011111

private theorem check_110000000010010001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110111 :=
  adaptiveCornerCheck_split box_110000000010010001110111 true check_1100000000100100011101110 check_1100000000100100011101111

private theorem check_11000000001001000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111011 :=
  adaptiveCornerCheck_split box_11000000001001000111011 false check_110000000010010001110110 check_110000000010010001110111

private theorem check_1100000000100100011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011101 :=
  adaptiveCornerCheck_split box_1100000000100100011101 true check_11000000001001000111010 check_11000000001001000111011

private theorem check_110000000010010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110 :=
  adaptiveCornerCheck_split box_110000000010010001110 false check_1100000000100100011100 check_1100000000100100011101

private def box_110000000010010001111 : RayRectangle := box_11000000001001000111.half true true

private def box_1100000000100100011110 : RayRectangle := box_110000000010010001111.half false false

private def box_11000000001001000111100 : RayRectangle := box_1100000000100100011110.half true false

private def box_110000000010010001111000 : RayRectangle := box_11000000001001000111100.half false false

private def pw116 := cornerPower qLo qHi (23/2048:ℚ) (8127439668,8127439671) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16769831/16777216:ℚ) (9993024205547,9993024205550) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (195801/16777216:ℚ) (8638096922,8638096925) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (629977/16777216:ℚ) (55055670508,55055670513) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (15958823/16777216:ℚ) (9237961315536,9237961315544) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw42,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (77/2048:ℚ) (55167493870,55167493875) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (16768681/16777216:ℚ) (9991938089139,9991938089143) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (188759/16777216:ℚ) (8150902487,8150902491) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (639319/16777216:ℚ) (56355277246,56355277251) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (15957673/16777216:ℚ) (9236906241442,9236906241449) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw121,pw52,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (33546543/33554432:ℚ) (9996273842657,9996273842660) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (384721/33554432:ℚ) (8398765068,8398765072) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1269457/33554432:ℚ) (55715274215,55715274220) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (31908143/33554432:ℚ) (9233602312374,9233602312382) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw121,pw116,![pw126,pw127,pw128,pw129]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (77/2048:ℚ) pw67.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((77/2048:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (1024/11:ℚ) (65640268713180,65640268716355) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (23/2048:ℚ) pw130.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((23/2048:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111000 : Fin 3 → ℚ := ![(2277/8192:ℚ), (2245/8192:ℚ), (-16102709/16777216:ℚ)]

private def mixed_110000000010010001111000 : ℚ := (-21/2:ℚ)

private def form_110000000010010001111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111000 mixed_110000000010010001111000

private theorem check_110000000010010001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111000) (cross:=mixed_110000000010010001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111000) (ps:=profiles) box_110000000010010001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110000000010010001111001 : RayRectangle := box_11000000001001000111100.half false true

private def pw131 := cornerPower qLo qHi (16776691/16777216:ℚ) (9999504031122,9999504031125) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (188941/16777216:ℚ) (8163362281,8163362284) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (639501/16777216:ℚ) (56380707079,56380707084) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (15949299/16777216:ℚ) (9229224808295,9229224808303) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw57,pw116,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (2048/77:ℚ) (39026689191553,39026689192921) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (77/2048:ℚ) (39/1024:ℚ) pw135.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((77/2048:ℚ):ℝ) ((39/1024:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(77/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111001 : Fin 3 → ℚ := ![(2319/8192:ℚ), (2245/8192:ℚ), (-16105943/16777216:ℚ)]

private def mixed_110000000010010001111001 : ℚ := (-21/2:ℚ)

private def form_110000000010010001111001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111001 mixed_110000000010010001111001

private theorem check_110000000010010001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111001) (cross:=mixed_110000000010010001111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111001) (ps:=profiles) box_110000000010010001111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt11 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11000000001001000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111100 :=
  adaptiveCornerCheck_split box_11000000001001000111100 false check_110000000010010001111000 check_110000000010010001111001

private def box_11000000001001000111101 : RayRectangle := box_1100000000100100011110.half true true

private def box_110000000010010001111010 : RayRectangle := box_11000000001001000111101.half false false

private def box_1100000000100100011110100 : RayRectangle := box_110000000010010001111010.half true false

private def pw136 := cornerPower qLo qHi (47/4096:ℚ) (8409251583,8409251587) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (4193027/4194304:ℚ) (9995174844571,9995174844574) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (49405/4194304:ℚ) (8765632630,8765632634) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (156925/4194304:ℚ) (54740605772,54740605777) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3989251/4194304:ℚ) (9236292484018,9236292484026) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw42,pw136,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (33551117/33554432:ℚ) (9998434186318,9998434186321) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (388339/33554432:ℚ) (8524295338,8524295341) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1264883/33554432:ℚ) (55397430755,55397430759) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (31904525/33554432:ℚ) (9231942944083,9231942944091) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw121,pw136,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (2048/23:ℚ) (64440364297757,64440364300844) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (23/2048:ℚ) (47/4096:ℚ) pw145.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((23/2048:ℚ):ℝ) ((47/4096:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(23/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011110100 : Fin 3 → ℚ := ![(2231/8192:ℚ), (531/2048:ℚ), (-8049963/8388608:ℚ)]

private def mixed_1100000000100100011110100 : ℚ := (-10:ℚ)

private def form_1100000000100100011110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011110100 mixed_1100000000100100011110100

private theorem check_1100000000100100011110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011110100) (cross:=mixed_1100000000100100011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011110100) (ps:=profiles) box_1100000000100100011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap16Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000000100100011110101 : RayRectangle := box_110000000010010001111010.half true true

private def box_11000000001001000111101010 : RayRectangle := box_1100000000100100011110101.half false false

private def pw146 := cornerPower qLo qHi (153/4096:ℚ) (54600791312,54600791317) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (4193459/4194304:ℚ) (9996807064069,9996807064072) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (48973/4194304:ℚ) (8644460811,8644460814) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (157517/4194304:ℚ) (55068275893,55068275898) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (3988659/4194304:ℚ) (9234120142203,9234120142211) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw146,pw136,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (33552225/33554432:ℚ) (9998957531169,9998957531172) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (395423/33554432:ℚ) (8772066189,8772066192) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1255583/33554432:ℚ) (54753253604,54753253609) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (31905633/33554432:ℚ) (9232451108197,9232451108205) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw146,pw6,![pw151,pw152,pw153,pw154]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (153/4096:ℚ) pw67.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((153/4096:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (4096/47:ℚ) (63867736638774,63867736641819) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (47/4096:ℚ) (3/256:ℚ) pw155.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((47/4096:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(47/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000111101010 : Fin 3 → ℚ := ![(555/2048:ℚ), (1073/4096:ℚ), (-16099607/16777216:ℚ)]

private def mixed_11000000001001000111101010 : ℚ := (-10:ℚ)

private def form_11000000001001000111101010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000111101010 mixed_11000000001001000111101010

private theorem check_11000000001001000111101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000111101010) (cross:=mixed_11000000001001000111101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000111101010) (ps:=profiles) box_11000000001001000111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt8 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11000000001001000111101011 : RayRectangle := box_1100000000100100011110101.half false true

private def box_110000000010010001111010110 : RayRectangle := box_11000000001001000111101011.half true false

private def pw156 := cornerPower qLo qHi (95/8192:ℚ) (8551483060,8551483063) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (33549949/33554432:ℚ) (9997882512439,9997882512442) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (393603/33554432:ℚ) (8708159703,8708159706) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1257859/33554432:ℚ) (54910646776,54910646781) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31907453/33554432:ℚ) (9233285840607,9233285840615) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw146,pw156,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (4194175/4194304:ℚ) (9999512533369,9999512533372) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (48769/4194304:ℚ) (8587457430,8587457434) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (157825/4194304:ℚ) (55239038191,55239038196) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (3987839/4194304:ℚ) (9231111466767,9231111466775) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw121,pw156,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower (2-qHi) (2-qLo) (4096/153:ℚ) (39132353780174,39132353781549) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (153/4096:ℚ) (77/2048:ℚ) pw165.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((153/4096:ℚ):ℝ) ((77/2048:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(153/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (47/4096:ℚ) (95/8192:ℚ) pw155.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((47/4096:ℚ):ℝ) ((95/8192:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(47/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111010110 : Fin 3 → ℚ := ![(1215/4096:ℚ), (689/2048:ℚ), (-16115625/16777216:ℚ)]

private def mixed_110000000010010001111010110 : ℚ := (-12:ℚ)

private def form_110000000010010001111010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111010110 mixed_110000000010010001111010110

private theorem check_110000000010010001111010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111010110) (cross:=mixed_110000000010010001111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111010110) (ps:=profiles) box_110000000010010001111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110000000010010001111010111 : RayRectangle := box_11000000001001000111101011.half true true

private def box_1100000000100100011110101110 : RayRectangle := box_110000000010010001111010111.half false false

private def pw166 := cornerPower qLo qHi (307/8192:ℚ) (54883872640,54883872645) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (8387919/8388608:ℚ) (9998698219144,9998698219147) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (97969/8388608:ℚ) (8647678380,8647678383) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (315057/8388608:ℚ) (55074648251,55074648255) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (7976271/8388608:ℚ) (9232199318009,9232199318017) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw166,pw156,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (16776977/16777216:ℚ) (9999774214946,9999774214949) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (196847/16777216:ℚ) (8711350930,8711350933) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (628975/16777216:ℚ) (54916943203,54916943208) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (15951633/16777216:ℚ) (9231365539087,9231365539095) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw166,pw6,![pw171,pw172,pw173,pw174]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (153/4096:ℚ) (307/8192:ℚ) pw165.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((153/4096:ℚ):ℝ) ((307/8192:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(153/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (8192/95:ℚ) (63587846400368,63587846403393) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (95/8192:ℚ) (3/256:ℚ) pw175.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((95/8192:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(95/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011110101110 : Fin 3 → ℚ := ![(511/2048:ℚ), (3/16:ℚ), (-16086191/16777216:ℚ)]

private def mixed_1100000000100100011110101110 : ℚ := (-8:ℚ)

private def form_1100000000100100011110101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011110101110 mixed_1100000000100100011110101110

private theorem check_1100000000100100011110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011110101110) (cross:=mixed_1100000000100100011110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011110101110) (ps:=profiles) box_1100000000100100011110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1100000000100100011110101111 : RayRectangle := box_110000000010010001111010111.half false true

private theorem check_1100000000100100011110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110101111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100011110101111) (main:=2) ![⟨(55025615813,55025615818),
    (1464523402864,1464523402918),
    (1467312044798,1467312044852)⟩,⟨(8622928477,8622928480),
    (737407886722,737407886760),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9231584758795,9231584758803),
    (9708494371681,9708494371689),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010001111010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111010111 :=
  adaptiveCornerCheck_split box_110000000010010001111010111 false check_1100000000100100011110101110 check_1100000000100100011110101111

private theorem check_11000000001001000111101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101011 :=
  adaptiveCornerCheck_split box_11000000001001000111101011 true check_110000000010010001111010110 check_110000000010010001111010111

private theorem check_1100000000100100011110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110101 :=
  adaptiveCornerCheck_split box_1100000000100100011110101 false check_11000000001001000111101010 check_11000000001001000111101011

private theorem check_110000000010010001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111010 :=
  adaptiveCornerCheck_split box_110000000010010001111010 true check_1100000000100100011110100 check_1100000000100100011110101

private def box_110000000010010001111011 : RayRectangle := box_11000000001001000111101.half false true

private def box_1100000000100100011110110 : RayRectangle := box_110000000010010001111011.half true false

private def box_11000000001001000111101100 : RayRectangle := box_1100000000100100011110110.half false false

private def box_110000000010010001111011000 : RayRectangle := box_11000000001001000111101100.half true false

private def pw176 := cornerPower qLo qHi (93/8192:ℚ) (8267902477,8267902481) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33548831/33554432:ℚ) (9997354465260,9997354465263) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (386529/33554432:ℚ) (8461409591,8461409595) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1267169/33554432:ℚ) (55556199105,55556199110) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31906335/33554432:ℚ) (9232773073112,9232773073120) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw121,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (155/4096:ℚ) (55736353129,55736353133) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (33549967/33554432:ℚ) (9997891014178,9997891014181) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (381297/33554432:ℚ) (8280600053,8280600057) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1274225/33554432:ℚ) (56047312451,56047312456) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (31903375/33554432:ℚ) (9231415528349,9231415528357) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw181,pw116,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (33552261/33554432:ℚ) (9998974535323,9998974535326) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (383099/33554432:ℚ) (8342711508,8342711511) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1271931/33554432:ℚ) (55887469945,55887469950) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (31901573/33554432:ℚ) (9230589113190,9230589113198) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw181,pw176,![pw186,pw187,pw188,pw189]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (77/2048:ℚ) (155/4096:ℚ) pw135.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((77/2048:ℚ):ℝ) ((155/4096:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(77/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (23/2048:ℚ) (93/8192:ℚ) pw145.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((23/2048:ℚ):ℝ) ((93/8192:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(23/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111011000 : Fin 3 → ℚ := ![(153/512:ℚ), (171/512:ℚ), (-16116543/16777216:ℚ)]

private def mixed_110000000010010001111011000 : ℚ := (-12:ℚ)

private def form_110000000010010001111011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111011000 mixed_110000000010010001111011000

private theorem check_110000000010010001111011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111011000) (cross:=mixed_110000000010010001111011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111011000) (ps:=profiles) box_110000000010010001111011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_110000000010010001111011001 : RayRectangle := box_11000000001001000111101100.half true true

private def box_1100000000100100011110110010 : RayRectangle := box_110000000010010001111011001.half false false

private def pw190 := cornerPower qLo qHi (309/8192:ℚ) (55451654275,55451654280) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33550547/33554432:ℚ) (9998164960505,9998164960508) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (384813/33554432:ℚ) (8401948582,8401948585) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1269549/33554432:ℚ) (55721674102,55721674107) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31903955/33554432:ℚ) (9231681527938,9231681527946) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw190,pw176,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (8388209/8388608:ℚ) (9999246130894,9999246130897) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (96655/8388608:ℚ) (8464567146,8464567150) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (316815/8388608:ℚ) (55562522750,55562522755) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (7975537/8388608:ℚ) (9230852810954,9230852810962) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw190,pw136,![pw195,pw196,pw197,pw198]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (77/2048:ℚ) (309/8192:ℚ) pw135.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((77/2048:ℚ):ℝ) ((309/8192:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(77/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw199 := cornerPower (2-qHi) (2-qLo) (8192/93:ℚ) (64151872240738,64151872243804) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (93/8192:ℚ) (47/4096:ℚ) pw199.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((93/8192:ℚ):ℝ) ((47/4096:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(93/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011110110010 : Fin 3 → ℚ := ![(611/2048:ℚ), (343/1024:ℚ), (-16116421/16777216:ℚ)]

private def mixed_1100000000100100011110110010 : ℚ := (-12:ℚ)

private def form_1100000000100100011110110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011110110010 mixed_1100000000100100011110110010

private theorem check_1100000000100100011110110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011110110010) (cross:=mixed_1100000000100100011110110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011110110010) (ps:=profiles) box_1100000000100100011110110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt26 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1100000000100100011110110011 : RayRectangle := box_110000000010010001111011001.half false true

private theorem check_1100000000100100011110110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100011110110011) (main:=2) ![⟨(55593936441,55593936446),
    (1470096931492,1470096931546),
    (1472878080131,1472878080185)⟩,⟨(8338466490,8338466493),
    (728286635544,728286635582),
    (732857329594,732857329632)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9231584758795,9231584758803),
    (9708494371681,9708494371689),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010001111011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111011001 :=
  adaptiveCornerCheck_split box_110000000010010001111011001 false check_1100000000100100011110110010 check_1100000000100100011110110011

private theorem check_11000000001001000111101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101100 :=
  adaptiveCornerCheck_split box_11000000001001000111101100 true check_110000000010010001111011000 check_110000000010010001111011001

private def box_11000000001001000111101101 : RayRectangle := box_1100000000100100011110110.half false true

private theorem check_11000000001001000111101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001000111101101) (main:=2) ![⟨(56021589710,56021589715),
    (1472878080131,1472878080185),
    (1478429231318,1478429231373)⟩,⟨(8267902477,8267902481),
    (723695497483,723695497521),
    (732857329594,732857329632)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9229706319171,9229706319179),
    (9707035869413,9707035869421),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100011110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110110 :=
  adaptiveCornerCheck_split box_1100000000100100011110110 false check_11000000001001000111101100 check_11000000001001000111101101

private def box_1100000000100100011110111 : RayRectangle := box_110000000010010001111011.half true true

private theorem check_1100000000100100011110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100011110111) (main:=2) ![⟨(55736353129,55736353133),
    (1467312044798,1467312044852),
    (1478429231318,1478429231373)⟩,⟨(8551483060,8551483063),
    (732857329594,732857329632),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9227828020634,9227828020642),
    (9705577211643,9705577211652),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111011 :=
  adaptiveCornerCheck_split box_110000000010010001111011 true check_1100000000100100011110110 check_1100000000100100011110111

private theorem check_11000000001001000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101 :=
  adaptiveCornerCheck_split box_11000000001001000111101 false check_110000000010010001111010 check_110000000010010001111011

private theorem check_1100000000100100011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110 :=
  adaptiveCornerCheck_split box_1100000000100100011110 true check_11000000001001000111100 check_11000000001001000111101

private def box_1100000000100100011111 : RayRectangle := box_110000000010010001111.half false true

private def box_11000000001001000111110 : RayRectangle := box_1100000000100100011111.half true false

private def box_110000000010010001111100 : RayRectangle := box_11000000001001000111110.half false false

private def box_1100000000100100011111000 : RayRectangle := box_110000000010010001111100.half true false

private def box_11000000001001000111110000 : RayRectangle := box_1100000000100100011111000.half false false

private def pw200 := cornerPower qLo qHi (45/4096:ℚ) (7849188942,7849188945) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4193597/4194304:ℚ) (9997328488250,9997328488253) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (46787/4194304:ℚ) (8040919423,8040919426) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (160451/4194304:ℚ) (56702857863,56702857868) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3987773/4194304:ℚ) (9230869320820,9230869320828) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw57,pw200,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (157/4096:ℚ) (56880518654,56880518659) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (16773771/16777216:ℚ) (9996745665143,9996745665147) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (183669/16777216:ℚ) (7805295138,7805295142) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (646517/16777216:ℚ) (57364235937,57364235942) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (15950475/16777216:ℚ) (9230303405534,9230303405542) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw205,pw52,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (16776085/16777216:ℚ) (9998931552621,9998931552624) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (185451/16777216:ℚ) (7925662621,7925662624) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (644203/16777216:ℚ) (57039157241,57039157246) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (15948693/16777216:ℚ) (9228669018698,9228669018705) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw205,pw200,![pw210,pw211,pw212,pw213]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (157/4096:ℚ) pw77.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((157/4096:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (45/4096:ℚ) pw130.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((45/4096:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000111110000 : Fin 3 → ℚ := ![(1197/4096:ℚ), (1195/4096:ℚ), (-16111551/16777216:ℚ)]

private def mixed_11000000001001000111110000 : ℚ := (-11:ℚ)

private def form_11000000001001000111110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000111110000 mixed_11000000001001000111110000

private theorem check_11000000001001000111110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000111110000) (cross:=mixed_11000000001001000111110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000111110000) (ps:=profiles) box_11000000001001000111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_11000000001001000111110001 : RayRectangle := box_1100000000100100011111000.half false true

private def box_110000000010010001111100010 : RayRectangle := box_11000000001001000111110001.half true false

private def pw214 := cornerPower qLo qHi (89/8192:ℚ) (7711409185,7711409188) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (33549857/33554432:ℚ) (9997839059152,9997839059155) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (369119/33554432:ℚ) (7865360126,7865360129) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1290719/33554432:ℚ) (57201541118,57201541123) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (31899169/33554432:ℚ) (9229486657346,9229486657354) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw205,pw214,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (33553235/33554432:ℚ) (9999434596204,9999434596207) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (365741/33554432:ℚ) (7751580276,7751580280) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1295533/33554432:ℚ) (57540053345,57540053350) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (31894355/33554432:ℚ) (9227279140207,9227279140215) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw79,pw214,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower (2-qHi) (2-qLo) (4096/157:ℚ) (38715434608674,38715434610024) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (157/4096:ℚ) (79/2048:ℚ) pw223.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((157/4096:ℚ):ℝ) ((79/2048:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(157/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (89/8192:ℚ) pw130.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((89/8192:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111100010 : Fin 3 → ℚ := ![(1163/4096:ℚ), (259/1024:ℚ), (-16106125/16777216:ℚ)]

private def mixed_110000000010010001111100010 : ℚ := (-10:ℚ)

private def form_110000000010010001111100010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111100010 mixed_110000000010010001111100010

private theorem check_110000000010010001111100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111100010) (cross:=mixed_110000000010010001111100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111100010) (ps:=profiles) box_110000000010010001111100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt15 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_110000000010010001111100011 : RayRectangle := box_11000000001001000111110001.half true true

private theorem check_110000000010010001111100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111100011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010001111100011) (main:=2) ![⟨(57167898995,57167899000),
    (1483965633192,1483965633247),
    (1489487418515,1489487418570)⟩,⟨(7780186499,7780186502),
    (709796225308,709796225345),
    (714450620269,714450620306)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9228767152266,9228767152274),
    (9707035869413,9707035869421),
    (9709223564520,9709223564528)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001000111110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110001 :=
  adaptiveCornerCheck_split box_11000000001001000111110001 true check_110000000010010001111100010 check_110000000010010001111100011

private theorem check_1100000000100100011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111000 :=
  adaptiveCornerCheck_split box_1100000000100100011111000 false check_11000000001001000111110000 check_11000000001001000111110001

private def box_1100000000100100011111001 : RayRectangle := box_110000000010010001111100.half true true

private def box_11000000001001000111110010 : RayRectangle := box_1100000000100100011111001.half false false

private def box_110000000010010001111100100 : RayRectangle := box_11000000001001000111110010.half true false

private def box_1100000000100100011111001000 : RayRectangle := box_110000000010010001111100100.half false false

private def pw224 := cornerPower qLo qHi (91/8192:ℚ) (7987867140,7987867143) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4193885/4194304:ℚ) (9998416710175,9998416710178) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (47011/4194304:ℚ) (8102021340,8102021343) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (160163/4194304:ℚ) (56541627852,56541627857) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3987549/4194304:ℚ) (9230047509633,9230047509641) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw57,pw224,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (313/8192:ℚ) (56593673186,56593673191) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (16775237/16777216:ℚ) (9998130480901,9998130480904) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (186299/16777216:ℚ) (7983180295,7983180299) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (643003/16777216:ℚ) (56870845716,56870845721) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (15949893/16777216:ℚ) (9229769604147,9229769604155) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw229,pw200,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (33552781/33554432:ℚ) (9999220152070,9999220152073) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (374387/33554432:ℚ) (8044018139,8044018142) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (1283699/33554432:ℚ) (56709229367,56709229372) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (31897997/33554432:ℚ) (9228949204814,9228949204822) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw229,pw224,![pw234,pw235,pw236,pw237]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (313/8192:ℚ) pw77.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((313/8192:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw238 := cornerPower (2-qHi) (2-qLo) (4096/45:ℚ) (65030883125055,65030883128186) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (45/4096:ℚ) (91/8192:ℚ) pw238.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((45/4096:ℚ):ℝ) ((91/8192:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw238 (B:=(45/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011111001000 : Fin 3 → ℚ := ![(155/512:ℚ), (85/256:ℚ), (-2014833/2097152:ℚ)]

private def mixed_1100000000100100011111001000 : ℚ := (-12:ℚ)

private def form_1100000000100100011111001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011111001000 mixed_1100000000100100011111001000

private theorem check_1100000000100100011111001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011111001000) (cross:=mixed_1100000000100100011111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011111001000) (ps:=profiles) box_1100000000100100011111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1100000000100100011111001001 : RayRectangle := box_110000000010010001111100100.half false true

private theorem check_1100000000100100011111001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100011111001001) (main:=2) ![(5649/1048576:ℚ), (769/1048576:ℚ), (1:ℚ)] ![(5997/1048576:ℚ), (211/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010001111100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111100100 :=
  adaptiveCornerCheck_split box_110000000010010001111100100 false check_1100000000100100011111001000 check_1100000000100100011111001001

private def box_110000000010010001111100101 : RayRectangle := box_11000000001001000111110010.half true true

private theorem check_110000000010010001111100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111100101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010001111100101) (main:=2) ![(5621/1048576:ℚ), (391/524288:ℚ), (1:ℚ)] ![(5997/1048576:ℚ), (859/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001000111110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110010 :=
  adaptiveCornerCheck_split box_11000000001001000111110010 true check_110000000010010001111100100 check_110000000010010001111100101

private def box_11000000001001000111110011 : RayRectangle := box_1100000000100100011111001.half false true

private theorem check_11000000001001000111110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001000111110011) (main:=2) ![(2839/524288:ℚ), (769/1048576:ℚ), (1:ℚ)] ![(6057/1048576:ℚ), (859/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111001 :=
  adaptiveCornerCheck_split box_1100000000100100011111001 false check_11000000001001000111110010 check_11000000001001000111110011

private theorem check_110000000010010001111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111100 :=
  adaptiveCornerCheck_split box_110000000010010001111100 true check_1100000000100100011111000 check_1100000000100100011111001

private def box_110000000010010001111101 : RayRectangle := box_11000000001001000111110.half false true

private theorem check_110000000010010001111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010001111101) (main:=2) ![(717/131072:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (859/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110 :=
  adaptiveCornerCheck_split box_11000000001001000111110 false check_110000000010010001111100 check_110000000010010001111101

private def box_11000000001001000111111 : RayRectangle := box_1100000000100100011111.half true true

private theorem check_11000000001001000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001000111111) (main:=2) ![(5621/1048576:ℚ), (199/262144:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111 :=
  adaptiveCornerCheck_split box_1100000000100100011111 true check_11000000001001000111110 check_11000000001001000111111

private theorem check_110000000010010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111 :=
  adaptiveCornerCheck_split box_110000000010010001111 false check_1100000000100100011110 check_1100000000100100011111

private theorem check_11000000001001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111 :=
  adaptiveCornerCheck_split box_11000000001001000111 true check_110000000010010001110 check_110000000010010001111

private theorem check_1100000000100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011 :=
  adaptiveCornerCheck_split box_1100000000100100011 false check_11000000001001000110 check_11000000001001000111

private theorem check_110000000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001 :=
  adaptiveCornerCheck_split box_110000000010010001 true check_1100000000100100010 check_1100000000100100011

private theorem check_11000000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000 :=
  adaptiveCornerCheck_split box_11000000001001000 false check_110000000010010000 check_110000000010010001

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) (hy : ((1/128:ℚ):ℝ)≤y ∧ y≤((3/256:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000000001001000.horizontal.Contains x := hx
  have hY : box_11000000001001000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000000001001000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG0RationalPack440Bin5P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG0RationalPack440Bin5P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩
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

private def box_0 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (2711443/8388608:ℚ) (1669523976564,1669523976587) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5677165/8388608:ℚ) (5385875627200,5385875627226) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (11100051/8388608:ℚ) (15587879178828,15587879178878) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (20721221/33554432:ℚ) (4658140565964,4658140565991) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12833211/33554432:ℚ) (2179784601644,2179784601669) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3944005/33554432:ℚ) (335955811589,335955811599) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (37498437/33554432:ℚ) (11926018536145,11926018536163) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-1486841/8388608:ℚ), (1795895/16777216:ℚ), (-6909727/8388608:ℚ)]

private def mixed_000 : ℚ := (-513693/2097152:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (16242557/33554432:ℚ) (3166543517642,3166543517670) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (534659/33554432:ℚ) (14149975595,14149975599) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (49796989/33554432:ℚ) (18695921683147,18695921683228) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (23266905/33554432:ℚ) (5597229210436,5597229210461) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6489689/33554432:ℚ) (739755216249,739755216265) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10287527/33554432:ℚ) (1535389588956,1535389588978) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (40044121/33554432:ℚ) (13234498370442,13234498370470) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2487527/8388608:ℚ), (531995/4194304:ℚ), (-13814307/16777216:ℚ)]

private def mixed_0010 : ℚ := (1123267/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (2424255/4194304:ℚ) (4194204333238,4194204333265) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (327103/4194304:ℚ) (175347902460,175347902468) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (721473/4194304:ℚ) (614315606530,614315606544) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5569983/4194304:ℚ) (15676814336806,15676814336857) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (26241897/33554432:ℚ) (6773261750657,6773261750678) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7312535/33554432:ℚ) (893838274661,893838274679) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1076073/33554432:ℚ) (42875736333,42875736337) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (34630505/33554432:ℚ) (10513035838160,10513035838167) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-331593/1048576:ℚ), (-414221/4194304:ℚ), (-14985357/16777216:ℚ)]

private def mixed_00110 : ℚ := (-2369193/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (24425439/33554432:ℚ) (6045354353514,6045354353538) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (740385/33554432:ℚ) (23704939200,23704939204) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (41202655/33554432:ℚ) (13846484462802,13846484462836) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (27389031/33554432:ℚ) (7248510065847,7248510065866) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2223207/33554432:ℚ) (135423417162,135423417169) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (6165401/33554432:ℚ) (682028807996,682028808011) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (35777639/33554432:ℚ) (11070312641081,11070312641092) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2139985/4194304:ℚ), (36089/2097152:ℚ), (-14733941/16777216:ℚ)]

private def mixed_001110 : ℚ := (909273/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw59 := cornerPower qLo qHi (25718527/33554432:ℚ) (6560407368450,6560407368471) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (552703/33554432:ℚ) (14914298479,14914298482) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3641601/33554432:ℚ) (296054030723,296054030733) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (38301439/33554432:ℚ) (12333325285784,12333325285805) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (7357159/8388608:ℚ) (8122490643644,8122490643659) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1031449/8388608:ℚ) (360828090241,360828090253) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (17127/8388608:ℚ) (545051121,545051124) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (8405735/8388608:ℚ) (10032379458455,10032379458458) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-1089587/2097152:ℚ), (-88091/262144:ℚ), (-15838159/16777216:ℚ)]

private def mixed_0011110 : ℚ := (-1893651/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw56,pw68,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (28520533/33554432:ℚ) (7728833016914,7728833016930) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (839595/33554432:ℚ) (28933247742,28933247747) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (36909141/33554432:ℚ) (11630333314577,11630333314592) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (29797557/33554432:ℚ) (8284469444449,8284469444463) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (437429/33554432:ℚ) (10294271151,10294271154) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3756875/33554432:ℚ) (311044461088,311044461098) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33991861/33554432:ℚ) (10207408468102,10207408468106) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(151701/262144:ℚ), (-155687/1048576:ℚ), (-15428867/16777216:ℚ)]

private def mixed_00111110 : ℚ := (49185/32768:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw46,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def pw80 := cornerPower qLo qHi (8154437/8388608:ℚ) (9561178589334,9561178589340) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (234171/8388608:ℚ) (34412780790,34412780794) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw80,pw81,pw81,pw80]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-136495/262144:ℚ), (-723039/2097152:ℚ), (-3960133/4194304:ℚ)]

private def mixed_00111111 : ℚ := (-239011/32768:ℚ)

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

private def pw84 := cornerPower qLo qHi (16508137/33554432:ℚ) (3248997712803,3248997712831) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33823511/33554432:ℚ) (10127398762104,10127398762108) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33285353/33554432:ℚ) (9873197460187,9873197460191) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw84,pw85,pw84,pw86]⟩

private def pw87 := cornerPower qLo qHi (26524775/33554432:ℚ) (6889349362288,6889349362308) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (23806873/33554432:ℚ) (5804505725725,5804505725749) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (9747559/33554432:ℚ) (1409634471306,1409634471328) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw87,pw88,pw89,pw87]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1486841/8388608:ℚ), (2443865/8388608:ℚ), (-6909727/8388608:ℚ)]

private def mixed_0100 : ℚ := (-141189/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw90,pw16,pw58] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw91 := cornerPower qLo qHi (11325925/16777216:ℚ) (5364535814926,5364535814951) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (22228507/16777216:ℚ) (15619502560726,15619502560776) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw91,pw92,pw91,pw91]⟩

private def pw93 := cornerPower qLo qHi (32103521/33554432:ℚ) (9323374273906,9323374273913) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (35005343/33554432:ℚ) (10693962510193,10693962510201) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (15326305/33554432:ℚ) (2888135492538,2888135492565) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw93,pw94,pw95,pw95]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-2192997/8388608:ℚ), (3374829/8388608:ℚ), (-7375209/8388608:ℚ)]

private def mixed_0101 : ℚ := (564967/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw58,pw18,pw82] (by decide +kernel) (gx:=gap0Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw97 := cornerPower qLo qHi (731611/1048576:ℚ) (5652481615588,5652481615613) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (579109/1048576:ℚ) (3902419064051,3902419064079) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (207323/1048576:ℚ) (766058257240,766058257256) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (993755/1048576:ℚ) (9184124130483,9184124130492) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (28924481/33554432:ℚ) (7903050850942,7903050850958) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (13018559/33554432:ℚ) (2229893195760,2229893195786) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (3758657/33554432:ℚ) (311278335474,311278335484) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw101,pw102,pw103,pw101]⟩

private def gap9Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-331593/1048576:ℚ), (1519467/4194304:ℚ), (-14985357/16777216:ℚ)]

private def mixed_011000 : ℚ := (7747/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt20 pt8 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw105,pw56,pw83] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw106 := cornerPower qLo qHi (31566995/33554432:ℚ) (9077622198939,9077622198948) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (18764653/33554432:ℚ) (3980527597894,3980527597922) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6401171/33554432:ℚ) (723826696991,723826697007) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (23178387/33554432:ℚ) (5563515909148,5563515909173) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw106,pw107,pw108,pw109]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001 : Fin 3 → ℚ := ![(-894667/2097152:ℚ), (2022499/4194304:ℚ), (-15488389/16777216:ℚ)]

private def mixed_011001 : ℚ := (470709/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw31,pw57,pw96] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw110 := cornerPower qLo qHi (27404619/33554432:ℚ) (7255049704449,7255049704468) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (10344117/33554432:ℚ) (1548797586761,1548797586783) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2238795/33554432:ℚ) (136931454534,136931454541) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31598923/33554432:ℚ) (9092178733888,9092178733897) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (7620151/8388608:ℚ) (8587472175091,8587472175103) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1817033/8388608:ℚ) (885251112735,885251112752) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (280119/8388608:ℚ) (45713538457,45713538462) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw114,pw115,pw116,pw114]⟩

private def gap11Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-1089587/2097152:ℚ), (577969/1048576:ℚ), (-15838159/16777216:ℚ)]

private def mixed_01101000 : ℚ := (55377/131072:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt23 pt12 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw57,pw78,pw118] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw119 := cornerPower qLo qHi (31645517/33554432:ℚ) (9113437198435,9113437198444) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (10297523/33554432:ℚ) (1537754834493,1537754834515) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (2285389/33554432:ℚ) (141475743813,141475743820) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (27451213/33554432:ℚ) (7274610272986,7274610273005) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw119,pw120,pw121,pw122]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101001 : Fin 3 → ℚ := ![(-666891/1048576:ℚ), (321797/524288:ℚ), (-15969409/16777216:ℚ)]

private def mixed_01101001 : ℚ := (354949/262144:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw45,pw68,pw96] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw123 := cornerPower qLo qHi (15630271/16777216:ℚ) (8938343350034,8938343350044) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1146945/16777216:ℚ) (142310736844,142310736852) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (98369/16777216:ℚ) (2901235577,2901235580) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16678847/16777216:ℚ) (9907229192071,9907229192074) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw67,pw3,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (31992665/33554432:ℚ) (9272398996813,9272398996821) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5756071/33554432:ℚ) (611667024016,611667024031) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (535385/33554432:ℚ) (14180440991,14180440995) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (29895513/33554432:ℚ) (8327676160473,8327676160486) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw132.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(-391665/524288:ℚ), (842437/1048576:ℚ), (-509851/524288:ℚ)]

private def mixed_011010100 : ℚ := (319845/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw56,pw132,pw90] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw133 := cornerPower qLo qHi (7894621/8388608:ℚ) (9082859243984,9082859243993) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1018275/8388608:ℚ) (353550946992,353550947003) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (30301/8388608:ℚ) (1346332636,1346332639) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw133,pw134,pw135,pw133]⟩

private def pw136 := cornerPower qLo qHi (15998025/16777216:ℚ) (9273954005418,9273954005426) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (779191/16777216:ℚ) (77112463836,77112463841) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (254903/16777216:ℚ) (13121740422,13121740426) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (16522313/16777216:ℚ) (9760262631839,9760262631844) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw131,pw3,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (32505967/33554432:ℚ) (9509297545386,9509297545392) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3145617/33554432:ℚ) (234740883195,234740883204) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (111/33554432:ℚ) (20592,20595) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (31457391/33554432:ℚ) (9027717345548,9027717345557) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw131,pw67,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw145 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw145.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-52805/131072:ℚ), (86671/262144:ℚ), (-7977171/8388608:ℚ)]

private def mixed_01101010100 : ℚ := (-191975/32768:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw145,pw82] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw146 := cornerPower qLo qHi (16145445/16777216:ℚ) (9409767026396,9409767026403) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1156059/16777216:ℚ) (144107249090,144107249097) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (107483/16777216:ℚ) (3338679771,3338679774) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw146,pw147,pw148,pw146]⟩

private def pw149 := cornerPower qLo qHi (33111829/33554432:ℚ) (9791742035253,9791742035258) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1491179/33554432:ℚ) (71908764790,71908764795) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (442603/33554432:ℚ) (10487927111,10487927115) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32063253/33554432:ℚ) (9304845779989,9304845779996) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw131,![pw149,pw150,pw151,pw152]⟩

private def gap16Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw144.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw144 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010 : Fin 3 → ℚ := ![(-48705/262144:ℚ), (30207/524288:ℚ), (-3960133/4194304:ℚ)]

private def mixed_011010101010 : ℚ := (-199241/16384:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt15 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw145,pw82] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw153 := cornerPower qLo qHi (8354819/8388608:ℚ) (9936233556008,9936233556011) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (558077/8388608:ℚ) (136303130859,136303130866) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (33789/8388608:ℚ) (1600111429,1600111432) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (7830531/8388608:ℚ) (8966267721110,8966267721120) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw153,pw154,pw155,pw156]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw145.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-204281/524288:ℚ), (216841/524288:ℚ), (-8013583/8388608:ℚ)]

private def mixed_011010101011 : ℚ := (-46185/8192:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw145,pw96] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw157 := cornerPower qLo qHi (8198081/8388608:ℚ) (9642412956879,9642412956884) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1239103/8388608:ℚ) (482567307833,482567307845) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (71617/8388608:ℚ) (5262954790,5262954793) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (7411649/8388608:ℚ) (8218045702070,8218045702084) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw131,pw42,![pw157,pw158,pw159,pw160]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw132.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-531019/524288:ℚ), (890043/1048576:ℚ), (-16497701/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (7989/2048:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt27 pt30 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw46,pw145,pw96] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw161 := cornerPower qLo qHi (16494111/16777216:ℚ) (9733870611509,9733870611514) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1331681/16777216:ℚ) (180316117836,180316117844) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (20961/16777216:ℚ) (250245255,250245258) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (15707679/16777216:ℚ) (9008605842648,9008605842657) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw144,pw67,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (33209139/33554432:ℚ) (9837390507153,9837390507157) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (4539597/33554432:ℚ) (419847353237,419847353249) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (178995/33554432:ℚ) (2497609169,2497609172) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (29539123/33554432:ℚ) (8170877303812,8170877303827) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw144,pw42,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw170.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011010101110 : Fin 3 → ℚ := ![(-285551/262144:ℚ), (893099/1048576:ℚ), (-2067223/2097152:ℚ)]

private def mixed_011010101110 : ℚ := (2045/512:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw171,pw145,pw96] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010101111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw172 := cornerPower qLo qHi (33060009/33554432:ℚ) (9767465074654,9767465074658) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (8883031/33554432:ℚ) (1216683259690,1216683259710) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1602729/33554432:ℚ) (80619333811,80619333817) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (26768553/33554432:ℚ) (6989974010260,6989974010280) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw67,pw15,![pw172,pw173,pw174,pw175]⟩

private def shift_011010110 : Fin 3 → ℚ := ![(-280527/524288:ℚ), (1127377/2097152:ℚ), (-15757735/16777216:ℚ)]

private def mixed_011010110 : ℚ := (97569/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt27 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw57,pw78,pw117] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def pw176 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (30234043/33554432:ℚ) (8477633503443,8477633503455) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15903301/33554432:ℚ) (3062357708144,3062357708171) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (5068219/33554432:ℚ) (499934341629,499934341642) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (26039739/33554432:ℚ) (6690746947976,6690746947998) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw15,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (32890109/33554432:ℚ) (9688025387663,9688025387668) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (13247235/33554432:ℚ) (2292292659857,2292292659882) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (3529981/33554432:ℚ) (281800849684,281800849694) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (24501501/33554432:ℚ) (6075219271216,6075219271239) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw42,pw176,![pw181,pw182,pw183,pw184]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101100 : Fin 3 → ℚ := ![(-23557/65536:ℚ), (458765/1048576:ℚ), (-15230093/16777216:ℚ)]

private def mixed_01101100 : ℚ := (32485/131072:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt38 pt25 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw16,pw171,pw104] (by decide +kernel) (gx:=gap5Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw185 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (29307739/33554432:ℚ) (8069666658437,8069666658452) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (29412517/33554432:ℚ) (8115440360029,8115440360044) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (12530523/33554432:ℚ) (2098860827573,2098860827598) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (20919131/33554432:ℚ) (4728852692719,4728852692746) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw7,pw185,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (7254789/8388608:ℚ) (7944090051189,7944090051204) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (5328123/8388608:ℚ) (4870561968960,4870561968986) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2011909/8388608:ℚ) (1040384729512,1040384729531) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (6206213/8388608:ℚ) (6202784570309,6202784570332) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw176,pw7,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (31771151/33554432:ℚ) (9170848832283,9170848832291) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (26949105/33554432:ℚ) (7064847328657,7064847328677) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (10799631/33554432:ℚ) (1658280590150,1658280590173) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (19188239/33554432:ℚ) (4123881595607,4123881595635) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw176,pw185,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw198.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw198 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-459167/2097152:ℚ), (95951/262144:ℚ), (-14406907/16777216:ℚ)]

private def mixed_0111000 : ℚ := (30969/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw69,pw198,pw44] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0111001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_0.horizontal.Contains x := hx
  have hY : box_0.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG0RationalPack440Bin5P2
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG0RationalPack440Bin5Verified (x y : ℝ) (hr : ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/64:ℚ):ℝ)≤y ∧ y≤((1/32:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((3/256:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (HlawkaHighG0RationalPack440Bin5P0.weights j i:ℝ))
      (fun k => (HlawkaHighG0RationalPack440Bin5P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr | hr
  · exact HlawkaHighG0RationalPack440Bin5P0.verified x y hr.1 hr.2
  · exact HlawkaHighG0RationalPack440Bin5P1.verified x y hr.1 hr.2
  · exact HlawkaHighG0RationalPack440Bin5P2.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/64:ℚ):ℝ)≤y ∧ y≤((1/32:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((3/256:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG0RationalPack440Bin5Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
