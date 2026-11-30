-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:16:10.439286+00:00
-- url     : https://prove2.me/submissions/3d01fb9f-c59c-49c5-bc3d-8cb298ee4f3f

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

namespace HlawkaLowerHigh6QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (3184561/8388608:ℚ) (2154273571977,2154273572002) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5204047/8388608:ℚ) (4692022668794,4692022668821) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (11573169/8388608:ℚ) (16653984447368,16653984447428) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (2767591/4194304:ℚ) (5173951445152,5173951445178) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1426713/4194304:ℚ) (1810194134299,1810194134322) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (670439/4194304:ℚ) (546881653660,546881653674) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (4864743/4194304:ℚ) (12649448191253,12649448191276) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-253469/2097152:ℚ), (849353/16777216:ℚ), (-3691499/4194304:ℚ)]

private def mixed_000 : ℚ := (-1581807/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (8247093/16777216:ℚ) (3244646921029,3244646921057) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (141515/16777216:ℚ) (5163196566,5163196569) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (25024309/16777216:ℚ) (18845877880191,18845877880274) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (11877725/16777216:ℚ) (5784646388494,5784646388518) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3489117/16777216:ℚ) (829943750690,829943750706) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (4899491/16777216:ℚ) (1421439203603,1421439203625) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (20266333/16777216:ℚ) (13491322977615,13491322977645) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2013695/8388608:ℚ), (575445/8388608:ℚ), (-14791397/16777216:ℚ)]

private def mixed_0010 : ℚ := (886351/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (19822949/33554432:ℚ) (4342168688504,4342168688531) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3045733/33554432:ℚ) (223037067815,223037067823) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5342875/33554432:ℚ) (543550302800,543550302813) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44988773/33554432:ℚ) (15916652023957,15916652024010) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (13594677/16777216:ℚ) (7164932226846,7164932226865) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3182539/16777216:ℚ) (717368671273,717368671289) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1011765/16777216:ℚ) (116658381992,116658381998) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17788981/16777216:ℚ) (10972547238700,10972547238710) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-427161/2097152:ℚ), (-174415/2097152:ℚ), (-3865191/4194304:ℚ)]

private def mixed_00110 : ℚ := (-1719863/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (24787019/33554432:ℚ) (6187808559835,6187808559858) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (378805/33554432:ℚ) (8194988233,8194988236) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (41564235/33554432:ℚ) (14039569957007,14039569957042) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (27967405/33554432:ℚ) (7492609175547,7492609175565) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2801581/33554432:ℚ) (195371362278,195371362287) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (5587027/33554432:ℚ) (583441259756,583441259770) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (36356013/33554432:ℚ) (11355296330901,11355296330914) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1766033/4194304:ℚ), (-17651/4194304:ℚ), (-481317/524288:ℚ)]

private def mixed_001110 : ℚ := (752115/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw59 := cornerPower qLo qHi (26164135/33554432:ℚ) (6741477474611,6741477474632) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (998311/33554432:ℚ) (38069751883,38069751887) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3195993/33554432:ℚ) (240727074384,240727074393) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (38747047/33554432:ℚ) (12561522328398,12561522328420) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (3742117/4194304:ℚ) (8345972082100,8345972082113) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (452187/4194304:ℚ) (292954026045,292954026055) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (72101/4194304:ℚ) (15958319970,15958319974) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (4266405/4194304:ℚ) (10273825141840,10273825141845) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-325215/1048576:ℚ), (-948963/4194304:ℚ), (-7953651/8388608:ℚ)]

private def mixed_0011110 : ℚ := (-685233/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw56,pw68,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (14467973/16777216:ℚ) (7908016460808,7908016460823) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (212091/16777216:ℚ) (9804555201,9804555204) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (18662277/16777216:ℚ) (11838486176451,11838486176467) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (15139571/16777216:ℚ) (8497685319410,8497685319422) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (459507/16777216:ℚ) (33389551351,33389551356) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1637645/16777216:ℚ) (250262156893,250262156902) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (17236723/16777216:ℚ) (10437565845106,10437565845112) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(607015/1048576:ℚ), (-214585/2097152:ℚ), (-15813663/16777216:ℚ)]

private def mixed_00111110 : ℚ := (230037/131072:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw46,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw80 := cornerPower qLo qHi (29533487/33554432:ℚ) (8168406508147,8168406508161) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (173359/33554432:ℚ) (2374117494,2374117497) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1923793/33554432:ℚ) (107677248586,107677248592) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (35824943/33554432:ℚ) (11093520386319,11093520386330) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (7875923/8388608:ℚ) (9048786712999,9048786713008) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (512685/8388608:ℚ) (119154444097,119154444103) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (11603/8388608:ℚ) (294037441,294037444) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (8400211/8388608:ℚ) (10021931837060,10021931837064) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw67,pw3,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw89.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-129545/262144:ℚ), (-210567/524288:ℚ), (-1018327/1048576:ℚ)]

private def mixed_001111110 : ℚ := (-969215/131072:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 2 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw68,pw89,pw91] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw92 := cornerPower qLo qHi (1938185/2097152:ℚ) (8825499907424,8825499907435) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (27895/2097152:ℚ) (10627870074,10627870077) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (2200329/2097152:ℚ) (10790925500094,10790925500103) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw92,pw93,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (3951077/4194304:ℚ) (9096599645674,9096599645683) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (18917/4194304:ℚ) (1914180356,1914180360) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (243227/4194304:ℚ) (109637494177,109637494183) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4213221/4194304:ℚ) (10071578651348,10071578651352) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw95,pw96,pw97,pw98]⟩

private def gap8Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011111110 : Fin 3 → ℚ := ![(598919/1048576:ℚ), (-140449/524288:ℚ), (-8080437/8388608:ℚ)]

private def mixed_0011111110 : ℚ := (147999/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 2 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt14 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw99,pw68,pw100] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw101 := cornerPower qLo qHi (33086329/33554432:ℚ) (9779792854774,9779792854779) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (468103/33554432:ℚ) (11461650358,11461650362) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw101,pw102,pw102,pw101]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0011111111 : Fin 3 → ℚ := ![(-534061/1048576:ℚ), (-429137/1048576:ℚ), (-16309113/16777216:ℚ)]

private def mixed_0011111111 : ℚ := (-984981/65536:ℚ)

private def form_0011111111 : CornerBilinear := cornerBilinearOf 2 shift_0011111111 mixed_0011111111

private theorem check_0011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111) (cross:=mixed_0011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111) (ps:=profiles) box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw89,pw104] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 false check_001111110 check_001111111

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

private def pw105 := cornerPower qLo qHi (4837533/8388608:ℚ) (4179164044289,4179164044317) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7745379/8388608:ℚ) (8812222317015,8812222317026) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (9031837/8388608:ℚ) (11242306189832,11242306189844) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw105,pw106,pw105,pw107]⟩

private def pw108 := cornerPower qLo qHi (3625591/4194304:ℚ) (7937830814950,7937830814965) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2665865/4194304:ℚ) (4875789010360,4875789010386) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1528439/4194304:ℚ) (2018988042377,2018988042401) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw108,pw109,pw110,pw108]⟩

private def gap9Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-253469/2097152:ℚ), (79531/524288:ℚ), (-3691499/4194304:ℚ)]

private def mixed_0100 : ℚ := (-15757/262144:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt20 pt3 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw112,pw113,pw114] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw115 := cornerPower qLo qHi (3312195/4194304:ℚ) (6878149221968,6878149221989) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (5076413/4194304:ℚ) (13532832441423,13532832441454) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw115,pw116,pw115,pw115]⟩

private def pw117 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (23932613/33554432:ℚ) (5853171677718,5853171677742) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (26399035/33554432:ℚ) (6837658237265,6837658237286) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (15544005/33554432:ℚ) (2953426676914,2953426676941) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32321221/33554432:ℚ) (9423779792012,9423779792018) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw117,pw7,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (31002491/33554432:ℚ) (8821680108202,8821680108212) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (36106373/33554432:ℚ) (11231962713429,11231962713441) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (22613883/33554432:ℚ) (5350291527132,5350291527157) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw117,pw0,![pw122,pw123,pw124,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw125.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-465727/4194304:ℚ), (387845/2097152:ℚ), (-3516403/4194304:ℚ)]

private def mixed_01010 : ℚ := (38775/1048576:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw126,pw44,pw100] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw127 := cornerPower qLo qHi (13847677/16777216:ℚ) (7377420128700,7377420128718) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15512451/16777216:ℚ) (8831789539973,8831789539983) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9653373/16777216:ℚ) (4164322157892,4164322157919) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw127,pw128,pw129,pw127]⟩

private def pw130 := cornerPower qLo qHi (4036021/4194304:ℚ) (9408509852773,9408509852780) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3304011/4194304:ℚ) (6851232248246,6851232248266) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1938869/4194304:ℚ) (2943478972457,2943478972484) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2987445/4194304:ℚ) (5840364438521,5840364438545) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw7,pw117,![pw130,pw131,pw132,pw133]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010110 : Fin 3 → ℚ := ![(-1836413/4194304:ℚ), (934733/2097152:ℚ), (-8861033/8388608:ℚ)]

private def mixed_010110 : ℚ := (479301/1048576:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw112,pw113,pw90] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw134 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (936907/1048576:ℚ) (8365461369327,8365461369340) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (898101/1048576:ℚ) (7822977307010,7822977307026) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (543691/1048576:ℚ) (3530961499776,3530961499804) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (805835/1048576:ℚ) (6587999169755,6587999169776) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw134,pw117,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (33281643/33554432:ℚ) (9871453311930,9871453311933) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (33827221/33554432:ℚ) (10129159464913,10129159464916) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (20698731/33554432:ℚ) (4650129915434,4650129915461) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw134,pw0,![pw139,pw140,pw141,pw141]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw18.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw125.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110 : Fin 3 → ℚ := ![(-26009/262144:ℚ), (926275/4194304:ℚ), (-14828071/16777216:ℚ)]

private def mixed_0101110 : ℚ := (3259/262144:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 2 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt24 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw100,pw17,pw55] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101111) (main:=2) ![(345901/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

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

private def pw142 := cornerPower qLo qHi (25353955/33554432:ℚ) (6413623238724,6413623238747) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16589085/33554432:ℚ) (3274284779163,3274284779191) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (8576739/33554432:ℚ) (1150864821634,1150864821654) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33742563/33554432:ℚ) (10089010351311,10089010351315) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (30533343/33554432:ℚ) (8611034184744,8611034184756) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (11409697/33554432:ℚ) (1809186988644,1809186988667) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (5367519/33554432:ℚ) (547529358748,547529358761) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw146,pw147,pw148,pw146]⟩

private def gap16Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-427161/2097152:ℚ), (719553/4194304:ℚ), (-3865191/4194304:ℚ)]

private def mixed_011000 : ℚ := (-65381/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt29 pt8 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw16,pw149,pw150] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw151 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (867823/1048576:ℚ) (7409102468164,7409102468182) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (442897/1048576:ℚ) (2551249977831,2551249977858) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (212463/1048576:ℚ) (796377867471,796377867488) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (998895/1048576:ℚ) (9259528508991,9259528508998) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw151,pw15,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (15676593/16777216:ℚ) (8980364985248,8980364985257) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (9489231/16777216:ℚ) (4052652914900,4052652914927) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (5190833/16777216:ℚ) (1557717881867,1557717881889) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (13579441/16777216:ℚ) (7152209191184,7152209191203) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw151,pw7,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw160.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(-24197/131072:ℚ), (815223/4194304:ℚ), (-7431591/8388608:ℚ)]

private def mixed_0110010 : ℚ := (67923/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt21 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw161,pw160,pw162] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw163 := cornerPower qLo qHi (3716041/4194304:ℚ) (8253983771803,8253983771817) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (2051127/4194304:ℚ) (3218132305827,3218132305855) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1094601/4194304:ℚ) (1189395896247,1189395896267) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw163,pw164,pw165,pw163]⟩

private def pw166 := cornerPower qLo qHi (501977/524288:ℚ) (9333966578194,9333966578201) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (218919/524288:ℚ) (2505216023277,2505216023303) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (108761/524288:ℚ) (826641692549,826641692565) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (436441/524288:ℚ) (7477676135266,7477676135284) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw151,![pw166,pw167,pw168,pw169]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100110 : Fin 3 → ℚ := ![(-1395469/2097152:ℚ), (1233581/2097152:ℚ), (-17554999/16777216:ℚ)]

private def mixed_01100110 : ℚ := (364807/262144:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt30 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw16,pw149,pw90] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half false false

private def pw170 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (30922341/33554432:ℚ) (8785560036640,8785560036650) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15215003/33554432:ℚ) (2854963031959,2854963031986) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7853669/33554432:ℚ) (1000921763902,1000921763920) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (28825189/33554432:ℚ) (7860094638638,7860094638653) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw170,pw151,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (8134763/8388608:ℚ) (9524642468802,9524642468808) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (4448149/8388608:ℚ) (3658693862732,3658693862760) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2367595/8388608:ℚ) (1346633334972,1346633334993) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (6561899/8388608:ℚ) (6775593317471,6775593317492) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw170,pw7,![pw175,pw176,pw177,pw178]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw57.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw160.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001110 : Fin 3 → ℚ := ![(-84939/524288:ℚ), (65147/262144:ℚ), (-7693631/8388608:ℚ)]

private def mixed_011001110 : ℚ := (8147/131072:ℚ)

private def form_011001110 : CornerBilinear := cornerBilinearOf 2 shift_011001110 mixed_011001110

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001110) (cross:=mixed_011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001110) (ps:=profiles) box_011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw113,pw57,pw69] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_011001111 : RayRectangle := box_01100111.half false true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011001111) (main:=2) ![(14263/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 false check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw179 := cornerPower qLo qHi (14342741/16777216:ℚ) (7799800335923,7799800335939) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4531627/16777216:ℚ) (1256038983663,1256038983683) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1759829/16777216:ℚ) (280495811928,280495811938) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (16439893/16777216:ℚ) (9683206409005,9683206409010) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (31503523/33554432:ℚ) (9048709776236,9048709776245) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (6245213/33554432:ℚ) (696075267820,696075267835) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2143395/33554432:ℚ) (127799227383,127799227390) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw183,pw184,pw185,pw183]⟩

private def gap23Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101000 : Fin 3 → ℚ := ![(-325215/1048576:ℚ), (230053/1048576:ℚ), (-7953651/8388608:ℚ)]

private def mixed_01101000 : ℚ := (-70459/262144:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt37 pt12 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw149,pw68,pw104] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw186 := cornerPower qLo qHi (16507441/16777216:ℚ) (9746341816829,9746341816834) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4464079/16777216:ℚ) (1226494325130,1226494325151) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1827377/16777216:ℚ) (297750635753,297750635763) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (14410289/16777216:ℚ) (7858101904296,7858101904311) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw186,pw187,pw188,pw189]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101001 : Fin 3 → ℚ := ![(-1057391/2097152:ℚ), (922295/2097152:ℚ), (-16369491/16777216:ℚ)]

private def mixed_01101001 : ℚ := (168251/131072:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt30 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw45,pw46,pw103] (by decide +kernel) (gx:=gap5Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw190 := cornerPower qLo qHi (15292003/16777216:ℚ) (8633691138437,8633691138449) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (2533789/16777216:ℚ) (499834129901,499834129914) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (611939/16777216:ℚ) (52578147363,52578147368) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16340579/16777216:ℚ) (9590655434646,9590655434651) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw42,pw67,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (32151331/33554432:ℚ) (9345390722991,9345390722998) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3500253/33554432:ℚ) (278048681403,278048681413) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (694051/33554432:ℚ) (21397100579,21397100583) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw194,pw195,pw196,pw194]⟩

private def gap25Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0110101000 : Fin 3 → ℚ := ![(-129545/262144:ℚ), (25023/65536:ℚ), (-1018327/1048576:ℚ)]

private def mixed_0110101000 : ℚ := (-569/65536:ℚ)

private def form_0110101000 : CornerBilinear := cornerBilinearOf 2 shift_0110101000 mixed_0110101000

private theorem check_0110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101000) (cross:=mixed_0110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101000) (ps:=profiles) box_0110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt40 pt16 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw197,pw89,pw162] (by decide +kernel) (gx:=gap7Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw198 := cornerPower qLo qHi (32825927/33554432:ℚ) (9658078328416,9658078328421) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (4922809/33554432:ℚ) (477392136934,477392136946) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1368647/33554432:ℚ) (62771206109,62771206114) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (30728775/33554432:ℚ) (8698554157226,8698554157238) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw198,pw199,pw200,pw201]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw89.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101001 : Fin 3 → ℚ := ![(-381835/524288:ℚ), (618901/1048576:ℚ), (-16511765/16777216:ℚ)]

private def mixed_0110101001 : ℚ := (244921/65536:ℚ)

private def form_0110101001 : CornerBilinear := cornerBilinearOf 2 shift_0110101001 mixed_0110101001

private theorem check_0110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101001) (cross:=mixed_0110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101001) (ps:=profiles) box_0110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt38 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw46,pw78,pw103] (by decide +kernel) (gx:=gap7Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw202 := cornerPower qLo qHi (32416563/33554432:ℚ) (9467877396872,9467877396878) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1137869/33554432:ℚ) (46843331446,46843331451) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (89293/33554432:ℚ) (829523284,829523287) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (33465139/33554432:ℚ) (9957854789030,9957854789033) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw88,pw3,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (32877075/33554432:ℚ) (9681941007803,9681941007808) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (2774509/33554432:ℚ) (192387586203,192387586211) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (371219/33554432:ℚ) (7936401605,7936401608) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (31828499/33554432:ℚ) (9197099660943,9197099660952) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw88,pw67,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw99.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-388583/524288:ℚ), (775191/1048576:ℚ), (-8276109/8388608:ℚ)]

private def mixed_01101010100 : ℚ := (187127/32768:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw68,pw99,pw162] (by decide +kernel) (gx:=gap27Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw211 := cornerPower qLo qHi (4077315/4194304:ℚ) (9561537260740,9561537260746) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (248061/4194304:ℚ) (113111122152,113111122159) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14083/4194304:ℚ) (1199109053,1199109056) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw211,pw212,pw213,pw211]⟩

private def pw214 := cornerPower qLo qHi (32781571/33554432:ℚ) (9637402001773,9637402001778) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (772861/33554432:ℚ) (25373976868,25373976872) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (248573/33554432:ℚ) (4203013868,4203013871) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33305859/33554432:ℚ) (9882839809069,9882839809073) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw210,pw3,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (33048075/33554432:ℚ) (9761877310502,9761877310507) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1554933/33554432:ℚ) (76842141745,76842141750) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (17931/33554432:ℚ) (65128678,65128681) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (32523787/33554432:ℚ) (9517561380853,9517561380859) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw210,pw88,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw223 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw223.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := 4*(pw210.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw210 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-6429/16384:ℚ), (193237/524288:ℚ), (-16369363/16777216:ℚ)]

private def mixed_0110101010100 : ℚ := (-64547/8192:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def pw224 := cornerPower qLo qHi (8246445/8388608:ℚ) (9732728569950,9732728569955) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (273235/8388608:ℚ) (43945798235,43945798240) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (11091/8388608:ℚ) (273739849,273739852) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw210,pw210,![pw224,pw225,pw226,pw224]⟩

private def pw227 := cornerPower qLo qHi (4173925/4194304:ℚ) (9923100426625,9923100426628) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (85915/4194304:ℚ) (21069136087,21069136091) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (20379/4194304:ℚ) (2153900576,2153900579) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (4108389/4194304:ℚ) (9677291147713,9677291147718) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw210,![pw227,pw228,pw229,pw230]⟩

private def gap30Cap : ℚ := 4*(pw222.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw222 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := 4*(pw222.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw222 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010 : Fin 3 → ℚ := ![(-21307/131072:ℚ), (-42927/262144:ℚ), (-16309113/16777216:ℚ)]

private def mixed_01101010101010 : ℚ := (-50431/2048:ℚ)

private def form_01101010101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010101010 mixed_01101010101010

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010) (cross:=mixed_01101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010) (ps:=profiles) box_01101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt19 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def box_011010101010110 : RayRectangle := box_01101010101011.half false false

private def pw231 := cornerPower qLo qHi (33207093/33554432:ℚ) (9836429914876,9836429914880) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (871627/33554432:ℚ) (30702235126,30702235130) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (85195/33554432:ℚ) (769998899,769998902) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (32944949/33554432:ℚ) (9713640607476,9713640607481) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw222,pw210,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (33291265/33554432:ℚ) (9875977049497,9875977049501) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (1311743/33554432:ℚ) (58685322322,58685322327) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (1023/33554432:ℚ) (695837,695840) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (32504833/33554432:ℚ) (9508771754612,9508771754618) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw222,pw88,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw240 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw240.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw240 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw223.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010110 : Fin 3 → ℚ := ![(-17091/32768:ℚ), (156095/262144:ℚ), (-16545141/16777216:ℚ)]

private def mixed_011010101010110 : ℚ := (-21877/2048:ℚ)

private def form_011010101010110 : CornerBilinear := cornerBilinearOf 2 shift_011010101010110 mixed_011010101010110

private theorem check_011010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010110) (cross:=mixed_011010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010110) (ps:=profiles) box_011010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011010101010111 : RayRectangle := box_01101010101011.half false true

private def box_0110101010101110 : RayRectangle := box_011010101010111.half false false

private def pw241 := cornerPower qLo qHi (8325431/8388608:ℚ) (9880895166218,9880895166221) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (194249/8388608:ℚ) (25589483294,25589483298) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (30409/8388608:ℚ) (1353946242,1353946246) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8227127/8388608:ℚ) (9696616595247,9696616595252) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw239,pw210,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (16705505/16777216:ℚ) (9932338553637,9932338553641) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (595999/16777216:ℚ) (50424022267,50424022272) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (6175/16777216:ℚ) (36066775,36066778) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (16246753/16777216:ℚ) (9503520463344,9503520463350) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw239,pw88,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw250 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw250.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw250 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101110 : Fin 3 → ℚ := ![(-3981/65536:ℚ), (499/1024:ℚ), (-16484739/16777216:ℚ)]

private def mixed_0110101010101110 : ℚ := (-12557/512:ℚ)

private def form_0110101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101110 mixed_0110101010101110

private theorem check_0110101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101110) (cross:=mixed_0110101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101110) (ps:=profiles) box_0110101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_0110101010101111 : RayRectangle := box_011010101010111.half false true

private def box_01101010101011110 : RayRectangle := box_0110101010101111.half true false

private def pw251 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (8341843/8388608:ℚ) (9911785338241,9911785338245) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (243373/8388608:ℚ) (36580606952,36580606957) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (13997/8388608:ℚ) (395841280,395841283) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (8178003/8388608:ℚ) (9605010368891,9605010368897) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw239,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (33467013/33554432:ℚ) (9958738619250,9958738619253) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (873851/33554432:ℚ) (30826491010,30826491014) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (87419/33554432:ℚ) (802100102,802100105) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (32680581/33554432:ℚ) (9590387058807,9590387058813) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw251,![pw256,pw257,pw258,pw259]⟩

private def gap35Cap : ℚ := 4*(pw249.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw249 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw223.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011110 : Fin 3 → ℚ := ![(-2105/32768:ℚ), (55459/131072:ℚ), (-8231479/8388608:ℚ)]

private def mixed_01101010101011110 : ℚ := (-9965/512:ℚ)

private def form_01101010101011110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101011110 mixed_01101010101011110

private theorem check_01101010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011110) (cross:=mixed_01101010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011110) (ps:=profiles) box_01101010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt49 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_01101010101011111 : RayRectangle := box_0110101010101111.half true true

private theorem check_01101010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101010101011111) (main:=2) ![(0:ℚ), (323/131072:ℚ), (1:ℚ)] ![(81/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101111 :=
  adaptiveCornerCheck_split box_0110101010101111 true check_01101010101011110 check_01101010101011111

private theorem check_011010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010111 :=
  adaptiveCornerCheck_split box_011010101010111 false check_0110101010101110 check_0110101010101111

private theorem check_01101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_split box_01101010101011 false check_011010101010110 check_011010101010111

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw260 := cornerPower qLo qHi (33257329/33554432:ℚ) (9860025609433,9860025609437) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2394255/33554432:ℚ) (152305121191,152305121199) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (227185/33554432:ℚ) (3644429238,3644429242) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31684465/33554432:ℚ) (9131221239099,9131221239108) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw210,pw67,![pw260,pw261,pw262,pw263]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw99.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010110 : Fin 3 → ℚ := ![(-27089/32768:ℚ), (364335/524288:ℚ), (-16540461/16777216:ℚ)]

private def mixed_0110101010110 : ℚ := (49301/8192:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt47 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw78,pw99,pw103] (by decide +kernel) (gx:=gap28Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private def box_01101010101110 : RayRectangle := box_0110101010111.half false false

private def pw264 := cornerPower qLo qHi (16727013/16777216:ℚ) (9952614185849,9952614185852) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (1098779/16777216:ℚ) (132955486207,132955486214) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (80869/16777216:ℚ) (2126867493,2126867496) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (15809509/16777216:ℚ) (9101344809811,9101344809820) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw222,pw67,![pw264,pw265,pw266,pw267]⟩

private def shift_01101010101110 : Fin 3 → ℚ := ![(-158611/131072:ℚ), (102005/131072:ℚ), (-16640971/16777216:ℚ)]

private def mixed_01101010101110 : ℚ := (46493/4096:ℚ)

private def form_01101010101110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101110 mixed_01101010101110

private theorem check_01101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101110) (cross:=mixed_01101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101110) (ps:=profiles) box_01101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt56 pt51 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw78,pw99,pw103] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_01101010101111 : RayRectangle := box_0110101010111.half false true

private theorem check_01101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101010101111) (main:=2) ![(0:ℚ), (1/256:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_011010101100 : RayRectangle := box_01101010110.half true false

private def pw268 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (32481261/33554432:ℚ) (9497844784037,9497844784043) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (4218899/33554432:ℚ) (373818517275,373818517286) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (1023981/33554432:ℚ) (39632905275,39632905279) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (31432685/33554432:ℚ) (9016482246705,9016482246714) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw67,pw268,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (2073783/2097152:ℚ) (9823960851961,9823960851965) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (219977/2097152:ℚ) (280492527821,280492527830) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (42167/2097152:ℚ) (20457942492,20457942496) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1942711/2097152:ℚ) (8858186831301,8858186831312) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw88,pw268,![pw273,pw274,pw275,pw276]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw89.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101100 : Fin 3 → ℚ := ![(-127205/262144:ℚ), (15457/32768:ℚ), (-16271651/16777216:ℚ)]

private def mixed_011010101100 : ℚ := (26477/16384:ℚ)

private def form_011010101100 : CornerBilinear := cornerBilinearOf 2 shift_011010101100 mixed_011010101100

private theorem check_011010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101100) (cross:=mixed_011010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101100) (ps:=profiles) box_011010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt58 pt44 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw197,pw99,pw90] (by decide +kernel) (gx:=gap27Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_011010101101 : RayRectangle := box_01101010110.half true true

private theorem check_011010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010101101) (main:=2) ![(1/256:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_split box_01101010110 true check_011010101100 check_011010101101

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

private def box_01101011000 : RayRectangle := box_0110101100.half false false

private def pw277 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (32251657/33554432:ℚ) (9391653000638,9391653000645) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (7594231/33554432:ℚ) (949024549702,949024549720) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (2891529/33554432:ℚ) (205406184193,205406184201) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (30154505/33554432:ℚ) (8442312124194,8442312124207) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw42,pw277,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (4019869/4194304:ℚ) (9348901955324,9348901955331) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (698723/4194304:ℚ) (583897648367,583897648381) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (218781/4194304:ℚ) (92693092251,92693092257) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (3888797/4194304:ℚ) (8870385423657,8870385423668) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw268,pw42,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (16446835/16777216:ℚ) (9689687937501,9689687937506) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (3476109/16777216:ℚ) (825044963423,825044963440) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (1242483/16777216:ℚ) (161551772334,161551772341) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (14873971/16777216:ℚ) (8262616778543,8262616778557) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw268,pw277,![pw286,pw287,pw288,pw289]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw78.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw68.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011000 : Fin 3 → ℚ := ![(-157973/524288:ℚ), (177053/524288:ℚ), (-15959083/16777216:ℚ)]

private def mixed_01101011000 : ℚ := (1677/4096:ℚ)

private def form_01101011000 : CornerBilinear := cornerBilinearOf 2 shift_01101011000 mixed_01101011000

private theorem check_01101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011000) (cross:=mixed_01101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011000) (ps:=profiles) box_01101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw43,pw78,pw90] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_01101011001 : RayRectangle := box_0110101100.half false true

private theorem check_01101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101011001) (main:=2) ![(97/8192:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_split box_0110101100 false check_01101011000 check_01101011001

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

private def pw290 := cornerPower qLo qHi (7941345/8388608:ℚ) (9168208712825,9168208712833) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2544415/8388608:ℚ) (1509481632361,1509481632383) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1125601/8388608:ℚ) (414408451852,414408451864) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (7417057/8388608:ℚ) (8227551794821,8227551794834) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw277,pw15,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (33342075/33554432:ℚ) (9899877811226,9899877811229) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (12795269/33554432:ℚ) (2169578930012,2169578930037) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (6079099/33554432:ℚ) (666959403978,666959403993) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (27050619/33554432:ℚ) (7107073463967,7107073463986) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw277,pw151,![pw294,pw295,pw296,pw297]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw46.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw298 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_011011000 : Fin 3 → ℚ := ![(-216441/1048576:ℚ), (569927/2097152:ℚ), (-15629825/16777216:ℚ)]

private def mixed_011011000 : ℚ := (8245/65536:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt34 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw298,pw56,pw112] (by decide +kernel) (gx:=gap41Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def box_01110000 : RayRectangle := box_0111000.half true false

private def pw299 := cornerPower qLo qHi (30645249/33554432:ℚ) (8661108887583,8661108887595) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (23880703/33554432:ℚ) (5833062445895,5833062445919) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (13868033/33554432:ℚ) (2464872019584,2464872019611) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (26450945/33554432:ℚ) (6858980779914,6858980779935) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw7,pw134,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (16491801/16777216:ℚ) (9731710034068,9731710034073) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (10771175/16777216:ℚ) (4954081727191,4954081727217) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (6006041/16777216:ℚ) (1962899833926,1962899833950) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (12297497/16777216:ℚ) (6112002641882,6112002641906) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw151,pw134,![pw303,pw304,pw305,pw306]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01110000 : Fin 3 → ℚ := ![(-145863/1048576:ℚ), (497051/2097152:ℚ), (-3805235/4194304:ℚ)]

private def mixed_01110000 : ℚ := (10105/262144:ℚ)

private def form_01110000 : CornerBilinear := cornerBilinearOf 2 shift_01110000 mixed_01110000

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110000) (cross:=mixed_01110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110000) (ps:=profiles) box_01110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt65 pt32 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw31,pw298,pw111] (by decide +kernel) (gx:=gap17Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_01110001 : RayRectangle := box_0111000.half true true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01110001) (main:=2) ![(109149/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 true check_01110000 check_01110001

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

private def pw307 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw307,pw307,pw308,pw309]⟩

private def pw310 := cornerPower qLo qHi (6945567/8388608:ℚ) (7414148747346,7414148747363) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (2751263/8388608:ℚ) (1708551422167,1708551422191) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3540193/8388608:ℚ) (2547846479304,2547846479331) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (9042719/8388608:ℚ) (11263782517546,11263782517558) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw310,pw311,pw312,pw313]⟩

private def shift_10000 : Fin 3 → ℚ := ![(30061/524288:ℚ), (575445/8388608:ℚ), (-14791397/16777216:ℚ)]

private def mixed_10000 : ℚ := (36501/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw18,pw161,pw47] (by decide +kernel) (gx:=gap16Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw314 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw314,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (1008753/1048576:ℚ) (9404782110946,9404782110953) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (484465/1048576:ℚ) (2941051487680,2941051487707) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (564111/1048576:ℚ) (3743450325447,3743450325475) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw317,pw318,pw319,pw317]⟩

private def pw320 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw321 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-344767/2097152:ℚ), (1034457/8388608:ℚ), (-13861375/16777216:ℚ)]

private def mixed_10001 : ℚ := (-193005/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw125,pw320,pw321] (by decide +kernel) (gx:=gap18Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw322 := cornerPower qLo qHi (12880877/16777216:ℚ) (6577892632650,6577892632672) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (4492269/16777216:ℚ) (1238792719988,1238792720008) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (5993491/16777216:ℚ) (1956402921952,1956402921977) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (19172333/16777216:ℚ) (12355394277660,12355394277681) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (14940281/16777216:ℚ) (8321076166836,8321076166849) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (2357369/16777216:ℚ) (445808783436,445808783448) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (3934087/16777216:ℚ) (1003853323584,1003853323602) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (17037433/16777216:ℚ) (10246942741438,10246942741442) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw326,pw327,pw328,pw329]⟩

private def shift_1001000 : Fin 3 → ℚ := ![(138571/1048576:ℚ), (-17651/4194304:ℚ), (-481317/524288:ℚ)]

private def mixed_1001000 : ℚ := (93147/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw149,pw160,pw126] (by decide +kernel) (gx:=gap23Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw330 := cornerPower qLo qHi (32165915/33554432:ℚ) (9352110452088,9352110452095) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (7000091/33554432:ℚ) (834067670175,834067670192) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (9777125/33554432:ℚ) (1416417242282,1416417242304) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw330,pw331,pw332,pw330]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(-28315/131072:ℚ), (340335/4194304:ℚ), (-7335981/8388608:ℚ)]

private def mixed_1001001 : ℚ := (-264839/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt68 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw45,pw298,pw79] (by decide +kernel) (gx:=gap24Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw333 := cornerPower qLo qHi (32295685/33554432:ℚ) (9411981779506,9411981779513) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (2935557/33554432:ℚ) (210385385726,210385385735) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (5453051/33554432:ℚ) (561422371863,561422371876) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw333,pw334,pw335,pw333]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(-22777/2097152:ℚ), (-214585/2097152:ℚ), (-15813663/16777216:ℚ)]

private def mixed_10010100 : ℚ := (-51693/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw197,pw43,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw336 := cornerPower qLo qHi (3892809/4194304:ℚ) (8884894445759,8884894445769) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (222793/4194304:ℚ) (95401630437,95401630443) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (563639/4194304:ℚ) (415387457857,415387457869) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (4154953/4194304:ℚ) (9851707244561,9851707244565) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (4063983/4194304:ℚ) (9512031923115,9512031923122) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (131823/4194304:ℚ) (41526606053,41526606057) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (392465/4194304:ℚ) (234043783718,234043783727) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw340,pw341,pw342,pw340]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(52705/524288:ℚ), (-140449/524288:ℚ), (-8080437/8388608:ℚ)]

private def mixed_1001010100 : ℚ := (-19959/32768:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt18 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw197,pw162] (by decide +kernel) (gx:=gap25Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw343 := cornerPower qLo qHi (32460643/33554432:ℚ) (9488290963719,9488290963725) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (45213/33554432:ℚ) (282089181,282089184) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1093789/33554432:ℚ) (43999916812,43999916817) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (33509219/33554432:ℚ) (9978651803019,9978651803022) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw88,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (8000029/8388608:ℚ) (9275821980497,9275821980505) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (135709/8388608:ℚ) (14494504821,14494504824) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (650723/8388608:ℚ) (173870559866,173870559874) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (8262173/8388608:ℚ) (9762166174691,9762166174696) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw88,pw67,![pw347,pw348,pw349,pw350]⟩

private def pw351 := cornerPower qLo qHi (32751477/33554432:ℚ) (9623383148800,9623383148805) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (245621/33554432:ℚ) (4124177140,4124177143) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (1851531/33554432:ℚ) (101337507873,101337507879) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw351,pw352,pw353,pw351]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(41765/65536:ℚ), (-327739/524288:ℚ), (-8267727/8388608:ℚ)]

private def mixed_100101010100 : ℚ := (50333/8192:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw78,pw162] (by decide +kernel) (gx:=gap29Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def box_10010101010100 : RayRectangle := box_1001010101010.half true false

private def pw354 := cornerPower qLo qHi (32811187/33554432:ℚ) (9651205537154,9651205537160) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (218957/33554432:ℚ) (3437455813,3437455816) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (743245/33554432:ℚ) (23850236115,23850236119) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (33335475/33554432:ℚ) (9896772000453,9896772000457) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw210,![pw354,pw355,pw356,pw357]⟩

private def pw358 := cornerPower qLo qHi (16263819/16777216:ℚ) (9519347589256,9519347589262) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (10891/16777216:ℚ) (88652480,88652483) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (775541/16777216:ℚ) (76540726316,76540726321) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (16525963/16777216:ℚ) (9763680305363,9763680305367) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw210,pw88,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (16495531/16777216:ℚ) (9735198846532,9735198846537) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (19541/16777216:ℚ) (223913166,223913169) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (543829/16777216:ℚ) (43609655525,43609655529) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw210,pw210,![pw362,pw363,pw364,pw362]⟩

private def shift_10010101010100 : Fin 3 → ℚ := ![(-30611/262144:ℚ), (-5525/16384:ℚ), (-16384515/16777216:ℚ)]

private def mixed_10010101010100 : ℚ := (-7055/256:ℚ)

private def form_10010101010100 : CornerBilinear := cornerBilinearOf 2 shift_10010101010100 mixed_10010101010100

private theorem check_10010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010100) (cross:=mixed_10010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010100) (ps:=profiles) box_10010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap31Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_10010101010101 : RayRectangle := box_1001010101010.half true true

private def box_100101010101010 : RayRectangle := box_10010101010101.half false false

private def pw365 := cornerPower qLo qHi (16453523/16777216:ℚ) (9695933827886,9695933827891) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (61549/16777216:ℚ) (1379829993,1379829996) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (454765/16777216:ℚ) (32845068407,32845068411) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (16584595/16777216:ℚ) (9818640806225,9818640806229) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw222,pw210,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (33262359/33554432:ℚ) (9862389333971,9862389333975) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (292073/33554432:ℚ) (5427096790,5427096794) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (554217/33554432:ℚ) (14979102738,14979102742) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (33000215/33554432:ℚ) (9739480053493,9739480053498) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw222,pw3,![pw369,pw370,pw371,pw372]⟩

private def gap43Cap : ℚ := 4*(pw239.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw239 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101010 : Fin 3 → ℚ := ![(-22479/65536:ℚ), (-6499/131072:ℚ), (-16309113/16777216:ℚ)]

private def mixed_100101010101010 : ℚ := (-80171/2048:ℚ)

private def form_100101010101010 : CornerBilinear := cornerBilinearOf 2 shift_100101010101010 mixed_100101010101010

private theorem check_100101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010) (cross:=mixed_100101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010) (ps:=profiles) box_100101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt19 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap43Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_100101010101011 : RayRectangle := box_10010101010101.half false true

private def pw373 := cornerPower qLo qHi (33419879/33554432:ℚ) (9936517716273,9936517716277) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (134553/33554432:ℚ) (1588811291,1588811294) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (658841/33554432:ℚ) (19702335536,19702335540) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (32895591/33554432:ℚ) (9690584852390,9690584852395) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw210,pw3,![pw373,pw374,pw375,pw376]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw240.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw240 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101011 : Fin 3 → ℚ := ![(-1653/8192:ℚ), (-19665/262144:ℚ), (-16327623/16777216:ℚ)]

private def mixed_100101010101011 : ℚ := (-2297/64:ℚ)

private def form_100101010101011 : CornerBilinear := cornerBilinearOf 2 shift_100101010101011 mixed_100101010101011

private theorem check_100101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101011) (cross:=mixed_100101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101011) (ps:=profiles) box_100101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap44Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_10010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 false check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 true check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def box_10010101010110 : RayRectangle := box_1001010101011.half true false

private def pw377 := cornerPower qLo qHi (4139459/4194304:ℚ) (9793543313942,9793543313946) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (10691/4194304:ℚ) (774774578,774774581) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (185917/4194304:ℚ) (71615260923,71615260929) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (4073923/4194304:ℚ) (9548932848639,9548932848645) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw88,pw210,![pw377,pw378,pw379,pw380]⟩

private def shift_10010101010110 : Fin 3 → ℚ := ![(236763/262144:ℚ), (-300509/262144:ℚ), (-16651889/16777216:ℚ)]

private def mixed_10010101010110 : ℚ := (99229/4096:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 2 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt79 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap33Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half true true

private def box_100101010101110 : RayRectangle := box_10010101010111.half true false

private def pw381 := cornerPower qLo qHi (33242437/33554432:ℚ) (9853028707137,9853028707141) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (49851/33554432:ℚ) (329310488,329310491) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (836283/33554432:ℚ) (28752557366,28752557370) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (32980293/33554432:ℚ) (9730162664349,9730162664353) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw210,pw222,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (16658803/16777216:ℚ) (9888365058311,9888365058315) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (12659/16777216:ℚ) (112522427,112522430) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (642701/16777216:ℚ) (56828516234,56828516239) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (16265587/16777216:ℚ) (9520987800227,9520987800233) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw88,pw222,![pw385,pw386,pw387,pw388]⟩

private def shift_100101010101110 : Fin 3 → ℚ := ![(1847/2048:ℚ), (-10609/8192:ℚ), (-4172717/4194304:ℚ)]

private def mixed_100101010101110 : ℚ := (49441/2048:ℚ)

private def form_100101010101110 : CornerBilinear := cornerBilinearOf 2 shift_100101010101110 mixed_100101010101110

private theorem check_100101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110) (cross:=mixed_100101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110) (ps:=profiles) box_100101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt87 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100101010101111 : RayRectangle := box_10010101010111.half true true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half true false

private def pw389 := cornerPower qLo qHi (33334733/33554432:ℚ) (9896422854521,9896422854524) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (88627/33554432:ℚ) (819738416,819738419) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (743987/33554432:ℚ) (23887985541,23887985545) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (32941517/33554432:ℚ) (9712036822173,9712036822178) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw210,pw239,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (33428671/33554432:ℚ) (9940661236119,9940661236123) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (5311/33554432:ℚ) (9467456,9467459) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (1174337/33554432:ℚ) (49245042788,49245042793) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (32511167/33554432:ℚ) (9511708716325,9511708716332) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw88,pw239,![pw393,pw394,pw395,pw396]⟩

private def shift_1001010101011110 : Fin 3 → ℚ := ![(149437/262144:ℚ), (-7991/65536:ℚ), (-8268553/8388608:ℚ)]

private def mixed_1001010101011110 : ℚ := (-18769/1024:ℚ)

private def form_1001010101011110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011110 mixed_1001010101011110

private theorem check_1001010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011110) (cross:=mixed_1001010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011110) (ps:=profiles) box_1001010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt88 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_1001010101011111 : RayRectangle := box_100101010101111.half true true

private def box_10010101010111110 : RayRectangle := box_1001010101011111.half false false

private def pw397 := cornerPower qLo qHi (8350521/8388608:ℚ) (9928133187180,9928133187183) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (5319/8388608:ℚ) (85410635,85410638) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (234695/8388608:ℚ) (34534910406,34534910411) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (8186681/8388608:ℚ) (9621169721520,9621169721526) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw251,pw239,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (4187823/4194304:ℚ) (9975520375753,9975520375756) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (6481/4194304:ℚ) (350462911,350462914) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (104785/4194304:ℚ) (28861456239,28861456243) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (4089519/4194304:ℚ) (9606937121648,9606937121654) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw251,pw3,![pw401,pw402,pw403,pw404]⟩

private def shift_10010101010111110 : Fin 3 → ℚ := ![(48367/131072:ℚ), (5549/32768:ℚ), (-16477253/16777216:ℚ)]

private def mixed_10010101010111110 : ℚ := (-7677/256:ℚ)

private def form_10010101010111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101010111110 mixed_10010101010111110

private theorem check_10010101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111110) (cross:=mixed_10010101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111110) (ps:=profiles) box_10010101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt85 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap36Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10010101010111111 : RayRectangle := box_1001010101011111.half false true

private theorem check_10010101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101010111111) (main:=2) ![(323/131072:ℚ), (0:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011111 :=
  adaptiveCornerCheck_split box_1001010101011111 false check_10010101010111110 check_10010101010111111

private theorem check_100101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_split box_100101010101111 true check_1001010101011110 check_1001010101011111

private theorem check_10010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 true check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 true check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw405 := cornerPower qLo qHi (16562401/16777216:ℚ) (9797823188721,9797823188726) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (309473/16777216:ℚ) (17845185827,17845185830) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1263391/16777216:ℚ) (165881694409,165881694416) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (16038113/16777216:ℚ) (9310813554368,9310813554375) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw67,pw88,![pw405,pw406,pw407,pw408]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(144693/262144:ℚ), (-45687/65536:ℚ), (-515335/524288:ℚ)]

private def mixed_100101010110 : ℚ := (138423/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt76 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw78,pw103] (by decide +kernel) (gx:=gap37Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw409 := cornerPower qLo qHi (33447063/33554432:ℚ) (9949331134119,9949331134122) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (416919/33554432:ℚ) (9539811833,9539811837) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2204521/33554432:ℚ) (133623804603,133623804610) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (31874199/33554432:ℚ) (9218038482397,9218038482405) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw67,pw210,![pw409,pw410,pw411,pw412]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(234831/524288:ℚ), (-143985/262144:ℚ), (-8206597/8388608:ℚ)]

private def mixed_1001010101110 : ℚ := (20967/4096:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt86 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw78,pw103] (by decide +kernel) (gx:=gap37Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def box_100101010111100 : RayRectangle := box_10010101011110.half false false

private def pw413 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (16634409/16777216:ℚ) (9865424888487,9865424888491) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (119337/16777216:ℚ) (3940833351,3940833355) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (929239/16777216:ℚ) (101940805488,101940805494) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (16110121/16777216:ℚ) (9377157864483,9377157864490) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw413,pw210,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (33447093/33554432:ℚ) (9949345278249,9949345278253) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (154805/33554432:ℚ) (1984189823,1984189826) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (1680203/33554432:ℚ) (86882751938,86882751944) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (32136373/33554432:ℚ) (9338500521475,9338500521482) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw413,pw222,![pw418,pw419,pw420,pw421]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw99.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111100 : Fin 3 → ℚ := ![(39079/65536:ℚ), (-29545/32768:ℚ), (-4132667/4194304:ℚ)]

private def mixed_100101010111100 : ℚ := (23659/2048:ℚ)

private def form_100101010111100 : CornerBilinear := cornerBilinearOf 2 shift_100101010111100 mixed_100101010111100

private theorem check_100101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111100) (cross:=mixed_100101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111100) (ps:=profiles) box_100101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap45Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100101010111101 : RayRectangle := box_10010101011110.half false true

private theorem check_100101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101010111101) (main:=2) ![(1959/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_split box_10010101011110 false check_100101010111100 check_100101010111101

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101011111) (main:=2) ![(1/256:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10010101100 : RayRectangle := box_1001010110.half false false

private def pw422 := cornerPower qLo qHi (7955953/8388608:ℚ) (9194953165487,9194953165495) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (615921/8388608:ℚ) (159364352316,159364352324) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1219087/8388608:ℚ) (470270697964,470270697977) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (8218097/8388608:ℚ) (9679753422003,9679753422008) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw268,pw42,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (16475007/16777216:ℚ) (9716007677799,9716007677804) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (746367/16777216:ℚ) (72027651650,72027651655) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1875073/16777216:ℚ) (310161914546,310161914556) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (15950719/16777216:ℚ) (9230527201944,9230527201952) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw268,pw67,![pw426,pw427,pw428,pw429]⟩

private def shift_10010101100 : Fin 3 → ℚ := ![(20583/32768:ℚ), (-201799/262144:ℚ), (-2089265/2097152:ℚ)]

private def mixed_10010101100 : ℚ := (121595/16384:ℚ)

private def form_10010101100 : CornerBilinear := cornerBilinearOf 2 shift_10010101100 mixed_10010101100

private theorem check_10010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101100) (cross:=mixed_10010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101100) (ps:=profiles) box_10010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw78,pw197,pw103] (by decide +kernel) (gx:=gap38Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101101 : RayRectangle := box_1001010110.half false true

private def pw430 := cornerPower qLo qHi (33401863/33554432:ℚ) (9928029074301,9928029074304) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (1944583/33554432:ℚ) (109527401383,109527401389) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (4346873/33554432:ℚ) (391949553319,391949553331) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (31304711/33554432:ℚ) (8958368532899,8958368532908) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw42,pw67,![pw430,pw431,pw432,pw433]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw78.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101101 : Fin 3 → ℚ := ![(92463/524288:ℚ), (-68849/524288:ℚ), (-16003525/16777216:ℚ)]

private def mixed_10010101101 : ℚ := (2503/4096:ℚ)

private def form_10010101101 : CornerBilinear := cornerBilinearOf 2 shift_10010101101 mixed_10010101101

private theorem check_10010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101101) (cross:=mixed_10010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101101) (ps:=profiles) box_10010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt98 pt74 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw78,pw46,pw103] (by decide +kernel) (gx:=gap46Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_split box_1001010110 false check_10010101100 check_10010101101

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def box_1001010111000 : RayRectangle := box_100101011100.half true false

private def pw434 := cornerPower qLo qHi (32814067/33554432:ℚ) (9652548247240,9652548247245) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (832499/33554432:ℚ) (28546628211,28546628215) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (2837517/33554432:ℚ) (199358211951,199358211959) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (32289779/33554432:ℚ) (9409253896243,9409253896250) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw67,pw413,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower qLo qHi (16620759/16777216:ℚ) (9852596981454,9852596981458) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (629975/16777216:ℚ) (55055393479,55055393484) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (1729321/16777216:ℚ) (272827925783,272827925792) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (15834327/16777216:ℚ) (9124000237820,9124000237829) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw268,pw413,![pw438,pw439,pw440,pw441]⟩

private def pw442 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw442.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw442 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111000 : Fin 3 → ℚ := ![(64467/262144:ℚ), (-61457/262144:ℚ), (-1009547/1048576:ℚ)]

private def mixed_1001010111000 : ℚ := (10699/8192:ℚ)

private def form_1001010111000 : CornerBilinear := cornerBilinearOf 2 shift_1001010111000 mixed_1001010111000

private theorem check_1001010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111000) (cross:=mixed_1001010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111000) (ps:=profiles) box_1001010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt100 pt98 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw68,pw103] (by decide +kernel) (gx:=gap38Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1001010111001 : RayRectangle := box_100101011100.half true true

private def box_10010101110010 : RayRectangle := box_1001010111001.half false false

private def pw443 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (33025157/33554432:ℚ) (9751149902975,9751149902980) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1043589/33554432:ℚ) (40842487752,40842487757) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (3150715/33554432:ℚ) (235344147294,235344147303) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (31976581/33554432:ℚ) (9265011609315,9265011609323) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw443,pw413,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (33328181/33554432:ℚ) (9893340027372,9893340027376) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (822325/33554432:ℚ) (27995663169,27995663174) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (2847691/33554432:ℚ) (200492338098,200492338106) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (31755317/33554432:ℚ) (9163605758588,9163605758596) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw443,pw88,![pw448,pw449,pw450,pw451]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw89.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-3/64:ℚ) (-1/32:ℚ) pw99.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101110010 : Fin 3 → ℚ := ![(74187/262144:ℚ), (-79435/262144:ℚ), (-4054307/4194304:ℚ)]

private def mixed_10010101110010 : ℚ := (7711/4096:ℚ)

private def form_10010101110010 : CornerBilinear := cornerBilinearOf 2 shift_10010101110010 mixed_10010101110010

private theorem check_10010101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110010) (cross:=mixed_10010101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110010) (ps:=profiles) box_10010101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt93 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw68,pw90] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_10010101110011 : RayRectangle := box_1001010111001.half false true

private theorem check_10010101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101110011) (main:=2) ![(1109/65536:ℚ), (1/256:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111001 :=
  adaptiveCornerCheck_split box_1001010111001 false check_10010101110010 check_10010101110011

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_split box_100101011100 true check_1001010111000 check_1001010111001

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101011101) (main:=2) ![(11877/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101111) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw452 := cornerPower qLo qHi (15584721/16777216:ℚ) (8897093020889,8897093020899) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (3001809/16777216:ℚ) (653881623564,653881623579) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (4338223/16777216:ℚ) (1172142222601,1172142222621) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (16633297/16777216:ℚ) (9864379629992,9864379629996) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw277,pw15,![pw452,pw453,pw454,pw455]⟩

private def pw456 := cornerPower qLo qHi (16627103/16777216:ℚ) (9858558137771,9858558137775) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1947039/16777216:ℚ) (329240203221,329240203231) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (3295841/16777216:ℚ) (758266688135,758266688151) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (15578527/16777216:ℚ) (8891489141209,8891489141219) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw277,pw42,![pw456,pw457,pw458,pw459]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(210207/524288:ℚ), (-978689/2097152:ℚ), (-4169317/4194304:ℚ)]

private def mixed_100101100 : ℚ := (330359/131072:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw46,pw149,pw162] (by decide +kernel) (gx:=gap40Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw460 := cornerPower qLo qHi (32202035/33554432:ℚ) (9368760789651,9368760789658) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (4939059/33554432:ℚ) (479892214810,479892214823) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (7643853/33554432:ℚ) (958871808465,958871808483) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw277,pw277,![pw460,pw461,pw462,pw460]⟩

private def pw463 := cornerPower qLo qHi (33188313/33554432:ℚ) (9827614365657,9827614365661) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (5925337/33554432:ℚ) (640419951417,640419951432) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (8754727/33554432:ℚ) (1188947933921,1188947933941) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (31091161/33554432:ℚ) (8861703456419,8861703456429) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw277,![pw463,pw464,pw465,pw466]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011010 : Fin 3 → ℚ := ![(92883/1048576:ℚ), (-7301/524288:ℚ), (-15655519/16777216:ℚ)]

private def mixed_1001011010 : ℚ := (10195/65536:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt106 pt73 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw56,pw57,pw103] (by decide +kernel) (gx:=gap50Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def box_100101101100 : RayRectangle := box_10010110110.half false false

private def pw467 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (32725361/33554432:ℚ) (9611223494516,9611223494522) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (4413809/33554432:ℚ) (401558580801,401558580813) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (7120527/33554432:ℚ) (856926169316,856926169334) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (31676785/33554432:ℚ) (9127713462655,9127713462664) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw277,pw467,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (32694199/33554432:ℚ) (9596721839902,9596721839907) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (5431223/33554432:ℚ) (557864633132,557864633146) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (8200265/33554432:ℚ) (1071831631887,1071831631906) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (31645623/33554432:ℚ) (9113485581713,9113485581722) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw472,pw277,![pw473,pw474,pw475,pw476]⟩

private def pw477 := cornerPower qLo qHi (16607079/16777216:ℚ) (9839747062691,9839747062695) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (2451303/16777216:ℚ) (474290612377,474290612390) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (3840153/16777216:ℚ) (966129615781,966129615799) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (15558503/16777216:ℚ) (8873381803170,8873381803180) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw472,pw467,![pw477,pw478,pw479,pw480]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw46.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw197.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101100 : Fin 3 → ℚ := ![(26163/262144:ℚ), (-2405/65536:ℚ), (-15733003/16777216:ℚ)]

private def mixed_100101101100 : ℚ := (3367/16384:ℚ)

private def form_100101101100 : CornerBilinear := cornerBilinearOf 2 shift_100101101100 mixed_100101101100

private theorem check_100101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101100) (cross:=mixed_100101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101100) (ps:=profiles) box_100101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt108 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw46,pw43,pw90] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_100101101101 : RayRectangle := box_10010110110.half false true

private theorem check_100101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101101101) (main:=2) ![(46077/524288:ℚ), (53791/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_split box_10010110110 false check_100101101100 check_100101101101

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010110111) (main:=2) ![(72011/1048576:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 true check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def box_100101110000 : RayRectangle := box_10010111000.half false false

private def pw481 := cornerPower qLo qHi (32843389/33554432:ℚ) (9666222637739,9666222637745) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (2434685/33554432:ℚ) (156401513507,156401513514) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (4905347/33554432:ℚ) (474710967717,474710967730) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (31794813/33554432:ℚ) (9181676666800,9181676666808) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw42,pw268,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (32772835/33554432:ℚ) (9633331687187,9633331687192) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (3412707/33554432:ℚ) (267107182097,267107182107) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (6024477/33554432:ℚ) (657486077257,657486077273) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (31724259/33554432:ℚ) (9149404783915,9149404783923) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw467,pw42,![pw485,pw486,pw487,pw488]⟩

private def pw489 := cornerPower qLo qHi (2082105/2097152:ℚ) (9886518321434,9886518321438) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (181561/2097152:ℚ) (206922257832,206922257841) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (342727/2097152:ℚ) (566420783821,566420783835) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (1951033/2097152:ℚ) (8918404897735,8918404897745) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw467,pw268,![pw489,pw490,pw491,pw492]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw68.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110000 : Fin 3 → ℚ := ![(37287/262144:ℚ), (-12713/131072:ℚ), (-15910429/16777216:ℚ)]

private def mixed_100101110000 : ℚ := (6859/16384:ℚ)

private def form_100101110000 : CornerBilinear := cornerBilinearOf 2 shift_100101110000 mixed_100101110000

private theorem check_100101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110000) (cross:=mixed_100101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110000) (ps:=profiles) box_100101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw68,pw46,pw90] (by decide +kernel) (gx:=gap53Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_100101110001 : RayRectangle := box_10010111000.half false true

private theorem check_100101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101110001) (main:=2) ![(53791/1048576:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_split box_10010111000 false check_100101110000 check_100101110001

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010111001) (main:=2) ![(4705/131072:ℚ), (97/8192:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw493 := cornerPower qLo qHi (29953911/33554432:ℚ) (8353473966487,8353473966500) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (8982391/33554432:ℚ) (1238323557182,1238323557203) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (11989129/33554432:ℚ) (1956958342875,1956958342900) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (34148215/33554432:ℚ) (10281924899831,10281924899836) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw15,pw151,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (15117289/16777216:ℚ) (8477871271458,8477871271471) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (6728681/16777216:ℚ) (2350189048047,2350189048073) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (7951383/16777216:ℚ) (3062194426585,3062194426612) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (17214441/16777216:ℚ) (10416188516974,10416188516980) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw151,pw7,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower qLo qHi (32187011/33554432:ℚ) (9361833806550,9361833806557) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (11215491/33554432:ℚ) (1760622551898,1760622551922) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (13950333/33554432:ℚ) (2488096760858,2488096760884) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw501,pw502,pw503,pw501]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(260841/1048576:ℚ), (-512911/2097152:ℚ), (-4135171/4194304:ℚ)]

private def mixed_10011000 : ℚ := (109605/131072:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw19,pw16,pw100] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw504 := cornerPower qLo qHi (31172081/33554432:ℚ) (8898286976662,8898286976672) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (10200561/33554432:ℚ) (1514868533027,1514868533049) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (12868111/33554432:ℚ) (2189187631969,2189187631995) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (33269233/33554432:ℚ) (9865619939000,9865619939004) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw170,pw151,![pw504,pw505,pw506,pw507]⟩

private def pw508 := cornerPower qLo qHi (16583601/16777216:ℚ) (9817708101311,9817708101315) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (4000689/16777216:ℚ) (1030922354427,1030922354446) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (5436495/16777216:ℚ) (1676169450123,1676169450146) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (15535025/16777216:ℚ) (8852168432105,8852168432116) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw170,pw15,![pw508,pw509,pw510,pw511]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110010 : Fin 3 → ℚ := ![(481055/1048576:ℚ), (-61399/131072:ℚ), (-17542623/16777216:ℚ)]

private def mixed_100110010 : ℚ := (216883/131072:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt73 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw57,pw19,pw162] (by decide +kernel) (gx:=gap54Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw512 := cornerPower qLo qHi (32164591/33554432:ℚ) (9351500331801,9351500331808) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (9095919/33554432:ℚ) (1263221522086,1263221522107) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (11875601/33554432:ℚ) (1927668984325,1927668984350) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw170,pw170,![pw512,pw513,pw514,pw512]⟩

private def pw515 := cornerPower qLo qHi (16587555/16777216:ℚ) (9821418471276,9821418471280) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (5053219/16777216:ℚ) (1492773712468,1492773712490) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (6481117/16777216:ℚ) (2214621365312,2214621365338) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (15538979/16777216:ℚ) (8855739726865,8855739726875) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw151,pw170,![pw515,pw516,pw517,pw518]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw57.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100110 : Fin 3 → ℚ := ![(3757/65536:ℚ), (34011/1048576:ℚ), (-15407605/16777216:ℚ)]

private def mixed_1001100110 : ℚ := (4411/65536:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 2 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt119 pt116 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw45,pw298,pw103] (by decide +kernel) (gx:=gap55Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def box_10011001110 : RayRectangle := box_1001100111.half false false

private def box_100110011100 : RayRectangle := box_10011001110.half true false

private def pw519 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (4083069/4194304:ℚ) (9582932714018,9582932714024) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (1068413/4194304:ℚ) (1144610952504,1144610952524) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (1421955/4194304:ℚ) (1800635233654,1800635233678) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (3951997/4194304:ℚ) (9099957021675,9099957021684) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw170,pw519,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (16334769/16777216:ℚ) (9585251242240,9585251242246) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (4800433/16777216:ℚ) (1376159579077,1376159579098) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (6209615/16777216:ℚ) (2069391499337,2069391499362) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (15810481/16777216:ℚ) (9102231721242,9102231721250) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw524,pw170,![pw525,pw526,pw527,pw528]⟩

private def pw529 := cornerPower qLo qHi (1036505/1048576:ℚ) (9818157559657,9818157559661) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (282841/1048576:ℚ) (1253329101173,1253329101193) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (372519/1048576:ℚ) (1939260942394,1939260942418) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (970969/1048576:ℚ) (8852601041687,8852601041697) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw524,pw519,![pw529,pw530,pw531,pw532]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw57.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw149.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110011100 : Fin 3 → ℚ := ![(32731/524288:ℚ), (10937/524288:ℚ), (-15471415/16777216:ℚ)]

private def mixed_100110011100 : ℚ := (1339/16384:ℚ)

private def form_100110011100 : CornerBilinear := cornerBilinearOf 2 shift_100110011100 mixed_100110011100

private theorem check_100110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110011100) (cross:=mixed_100110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110011100) (ps:=profiles) box_100110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw57,pw160,pw90] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_100110011101 : RayRectangle := box_10011001110.half true true

private theorem check_100110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110011101) (main:=2) ![(20383/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(193339/1048576:ℚ), (17589/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001110 :=
  adaptiveCornerCheck_split box_10011001110 true check_100110011100 check_100110011101

private def box_10011001111 : RayRectangle := box_1001100111.half false true

private theorem check_10011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011001111) (main:=2) ![(189927/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw533 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (15628475/16777216:ℚ) (8936715549251,8936715549261) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (7239867/16777216:ℚ) (2639402561618,2639402561644) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (8488773/16777216:ℚ) (3396637957349,3396637957377) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (16677051/16777216:ℚ) (9905538370302,9905538370305) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw533,pw7,![pw534,pw535,pw536,pw537]⟩

private def pw538 := cornerPower qLo qHi (33203631/33554432:ℚ) (9834804592721,9834804592725) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (12232111/33554432:ℚ) (2020191763331,2020191763356) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (15030865/33554432:ℚ) (2800393747888,2800393747915) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (31106479/33554432:ℚ) (8868624377594,8868624377604) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw533,pw151,![pw538,pw539,pw540,pw541]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw160.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110100 : Fin 3 → ℚ := ![(12303/262144:ℚ), (110207/2097152:ℚ), (-7635455/8388608:ℚ)]

private def mixed_100110100 : ℚ := (719/16384:ℚ)

private def form_100110100 : CornerBilinear := cornerBilinearOf 2 shift_100110100 mixed_100110100

private theorem check_100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110100) (cross:=mixed_100110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110100) (ps:=profiles) box_100110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt116 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw298,pw32,pw162] (by decide +kernel) (gx:=gap58Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def pw542 := cornerPower qLo qHi (1007089/1048576:ℚ) (9380205240406,9380205240413) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (417265/1048576:ℚ) (2321224241042,2321224241068) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (500239/1048576:ℚ) (3094265701128,3094265701156) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw533,pw533,![pw542,pw543,pw544,pw542]⟩

private def pw545 := cornerPower qLo qHi (16623839/16777216:ℚ) (9855490945369,9855490945373) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (7186655/16777216:ℚ) (2608721664107,2608721664133) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (8541985/16777216:ℚ) (3430446600465,3430446600492) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (15575263/16777216:ℚ) (8888536636238,8888536636248) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw7,pw533,![pw545,pw546,pw547,pw548]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw298.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw298 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw298.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw298 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw549 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw550 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1001101010 : Fin 3 → ℚ := ![(21979/524288:ℚ), (31233/524288:ℚ), (-237603/262144:ℚ)]

private def mixed_1001101010 : ℚ := (579/16384:ℚ)

private def form_1001101010 : CornerBilinear := cornerBilinearOf 2 shift_1001101010 mixed_1001101010

private theorem check_1001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101010) (cross:=mixed_1001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101010) (ps:=profiles) box_1001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt126 pt70 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw549,pw550,pw103] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def box_100110101100 : RayRectangle := box_10011010110.half true false

private def pw551 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (4089293/4194304:ℚ) (9606095662321,9606095662327) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (1598925/4194304:ℚ) (2168539236478,2168539236503) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (1940019/4194304:ℚ) (2946246580799,2946246580826) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (3958221/4194304:ℚ) (9122682407713,9122682407722) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw533,pw551,![pw552,pw553,pw554,pw555]⟩

private def pw556 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (16368571/16777216:ℚ) (9616708045788,9616708045793) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (6931387/16777216:ℚ) (2463390683861,2463390683887) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (8272965/16777216:ℚ) (3260794732696,3260794732724) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (15844283/16777216:ℚ) (9133094540630,9133094540639) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw556,pw533,![pw557,pw558,pw559,pw560]⟩

private def pw561 := cornerPower qLo qHi (33223953/33554432:ℚ) (9844346678689,9844346678693) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (13301009/33554432:ℚ) (2307058262689,2307058262715) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (16059119/33554432:ℚ) (3110049797780,3110049797808) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (31126801/33554432:ℚ) (8877809264510,8877809264520) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw556,pw551,![pw561,pw562,pw563,pw564]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw298.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw298 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw19.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110101100 : Fin 3 → ℚ := ![(737/16384:ℚ), (13601/262144:ℚ), (-954045/1048576:ℚ)]

private def mixed_100110101100 : ℚ := (685/16384:ℚ)

private def form_100110101100 : CornerBilinear := cornerBilinearOf 2 shift_100110101100 mixed_100110101100

private theorem check_100110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110101100) (cross:=mixed_100110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110101100) (ps:=profiles) box_100110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw298,pw16,pw90] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_100110101101 : RayRectangle := box_10011010110.half true true

private theorem check_100110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110101101) (main:=2) ![(4365/16384:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(157965/524288:ℚ), (125939/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010110 :=
  adaptiveCornerCheck_split box_10011010110 true check_100110101100 check_100110101101

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private theorem check_10011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011010111) (main:=2) ![(311965/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_100110110000 : RayRectangle := box_10011011000.half true false

private def pw565 := cornerPower qLo qHi (32679989/33554432:ℚ) (9590111709009,9590111709014) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (10659893/33554432:ℚ) (1624401404599,1624401404622) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (13457355/33554432:ℚ) (2350187110466,2350187110492) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (31631413/33554432:ℚ) (9107000329281,9107000329290) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw151,pw524,![pw565,pw566,pw567,pw568]⟩

private def pw569 := cornerPower qLo qHi (4086891/4194304:ℚ) (9597154045632,9597154045637) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (1465451/4194304:ℚ) (1888711782935,1888711782959) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1811349/4194304:ℚ) (2642598052716,2642598052743) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (3955819/4194304:ℚ) (9113909624125,9113909624133) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw551,pw151,![pw569,pw570,pw571,pw572]⟩

private def pw573 := cornerPower qLo qHi (33187165/33554432:ℚ) (9827075575796,9827075575800) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (11167069/33554432:ℚ) (1748589920932,1748589920955) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (13998755/33554432:ℚ) (2501798789523,2501798789549) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (31090013/33554432:ℚ) (8861184851702,8861184851712) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw551,pw524,![pw573,pw574,pw575,pw576]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw160.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw45.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110000 : Fin 3 → ℚ := ![(27463/524288:ℚ), (10009/262144:ℚ), (-15363631/16777216:ℚ)]

private def mixed_100110110000 : ℚ := (941/16384:ℚ)

private def form_100110110000 : CornerBilinear := cornerBilinearOf 2 shift_100110110000 mixed_100110110000

private theorem check_100110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110000) (cross:=mixed_100110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110000) (ps:=profiles) box_100110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw160,pw298,pw90] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_100110110001 : RayRectangle := box_10011011000.half true true

private theorem check_100110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110110001) (main:=2) ![(109149/524288:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(125939/524288:ℚ), (193339/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011000 :=
  adaptiveCornerCheck_split box_10011011000 true check_100110110000 check_100110110001

private def box_10011011001 : RayRectangle := box_1001101100.half false true

private theorem check_10011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011011001) (main:=2) ![(62031/262144:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_100111000000 : RayRectangle := box_10011100000.half true false

private def pw577 := cornerPower qLo qHi (32675301/33554432:ℚ) (9587931339317,9587931339323) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (6460901/33554432:ℚ) (734560875269,734560875285) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (9267739/33554432:ℚ) (1301250291937,1301250291958) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (31626725/33554432:ℚ) (9104861163082,9104861163091) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw15,pw472,![pw577,pw578,pw579,pw580]⟩

private def pw581 := cornerPower qLo qHi (32666029/33554432:ℚ) (9583619508762,9583619508768) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (7500205/33554432:ℚ) (930468636858,930468636876) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (10325587/33554432:ℚ) (1544402494557,1544402494580) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (31617453/33554432:ℚ) (9100630832787,9100630832796) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw519,pw15,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (8293349/8388608:ℚ) (9820614232348,9820614232352) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (1739749/8388608:ℚ) (826320223010,826320223027) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (2454555/8388608:ℚ) (1425864837470,1425864837492) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (7769061/8388608:ℚ) (8854965630243,8854965630254) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw519,pw472,![pw585,pw586,pw587,pw588]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw43.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw56.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000000 : Fin 3 → ℚ := ![(20163/262144:ℚ), (-625/262144:ℚ), (-15592091/16777216:ℚ)]

private def mixed_100111000000 : ℚ := (2019/16384:ℚ)

private def form_100111000000 : CornerBilinear := cornerBilinearOf 2 shift_100111000000 mixed_100111000000

private theorem check_100111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000000) (cross:=mixed_100111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000000) (ps:=profiles) box_100111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw43,pw57,pw90] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_100111000001 : RayRectangle := box_10011100000.half true true

private theorem check_100111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111000001) (main:=2) ![(14263/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(17589/131072:ℚ), (94519/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_split box_10011100000 true check_100111000000 check_100111000001

private def box_10011100001 : RayRectangle := box_1001110000.half false true

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011100001) (main:=2) ![(137767/1048576:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw589 := cornerPower qLo qHi (3520977/4194304:ℚ) (7577885767442,7577885767460) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (2472401/4194304:ℚ) (4326992396864,4326992396891) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (2770479/4194304:ℚ) (5182511353794,5182511353820) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (4569553/4194304:ℚ) (11454667839181,11454667839194) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw7,pw117,![pw589,pw590,pw591,pw592]⟩

private def pw593 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw117,pw0,![pw593,pw593,pw594,pw595]⟩

private def pw596 := cornerPower qLo qHi (32582949/33554432:ℚ) (9545016122223,9545016122229) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (24194341/33554432:ℚ) (5954949967031,5954949967055) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (26137307/33554432:ℚ) (6730524660634,6730524660655) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw596,pw597,pw598,pw596]⟩

private def shift_101000 : Fin 3 → ℚ := ![(78941/524288:ℚ), (-387825/4194304:ℚ), (-16306721/16777216:ℚ)]

private def mixed_101000 : ℚ := (284119/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt137 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw111,pw69,pw70] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def box_10100100 : RayRectangle := box_1010010.half true false

private def pw599 := cornerPower qLo qHi (7590633/8388608:ℚ) (8534808023015,8534808023028) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (4444905/8388608:ℚ) (3654465678265,3654465678293) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (4992279/8388608:ℚ) (4393024596544,4393024596571) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (8639209/8388608:ℚ) (10477611421418,10477611421424) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw7,pw134,![pw599,pw600,pw601,pw602]⟩

private def pw603 := cornerPower qLo qHi (3815555/4194304:ℚ) (8607054952556,8607054952568) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (2766979/4194304:ℚ) (5172138173958,5172138173984) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (3000189/4194304:ℚ) (5879901645698,5879901645722) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (4339843/4194304:ℚ) (10555524427392,10555524427399) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw134,pw117,![pw603,pw604,pw605,pw606]⟩

private def pw607 := cornerPower qLo qHi (32416727/33554432:ℚ) (9467953315638,9467953315645) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (19833815/33554432:ℚ) (4345941774789,4345941774817) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (22109225/33554432:ℚ) (5162288169268,5162288169294) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw134,pw134,![pw607,pw608,pw609,pw607]⟩

private def shift_10100100 : Fin 3 → ℚ := ![(777551/1048576:ℚ), (-81705/131072:ℚ), (-2798837/2097152:ℚ)]

private def mixed_10100100 : ℚ := (302429/262144:ℚ)

private def form_10100100 : CornerBilinear := cornerBilinearOf 2 shift_10100100 mixed_10100100

private theorem check_10100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100100) (cross:=mixed_10100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100100) (ps:=profiles) box_10100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw17,pw31,pw100] (by decide +kernel) (gx:=gap42Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10100101 : RayRectangle := box_1010010.half true true

private def box_101001010 : RayRectangle := box_10100101.half false false

private def pw610 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (31389483/33554432:ℚ) (8996848470190,8996848470199) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (18806571/33554432:ℚ) (3994630328840,3994630328867) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (21039317/33554432:ℚ) (4771986084449,4771986084476) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (33486635/33554432:ℚ) (9967994635462,9967994635465) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw610,pw134,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (8325977/8388608:ℚ) (9881922258652,9881922258656) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (4131673/8388608:ℚ) (3254787652206,3254787652234) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (4781223/8388608:ℚ) (4102324196076,4102324196104) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (7801689/8388608:ℚ) (8913980386820,8913980386830) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw610,pw7,![pw615,pw616,pw617,pw618]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001010 : Fin 3 → ℚ := ![(4665/131072:ℚ), (38619/524288:ℚ), (-942693/1048576:ℚ)]

private def mixed_101001010 : ℚ := (3139/131072:ℚ)

private def form_101001010 : CornerBilinear := cornerBilinearOf 2 shift_101001010 mixed_101001010

private theorem check_101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001010) (cross:=mixed_101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001010) (ps:=profiles) box_101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt70 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw550,pw161,pw162] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_101001011 : RayRectangle := box_10100101.half false true

private def box_1010010110 : RayRectangle := box_101001011.half true false

private def pw619 := cornerPower qLo qHi (32344035/33554432:ℚ) (9434324812811,9434324812818) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (17663971/33554432:ℚ) (3616861636956,3616861636984) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (20084765/33554432:ℚ) (4433417037517,4433417037544) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw610,pw610,![pw619,pw620,pw621,pw619]⟩

private def pw622 := cornerPower qLo qHi (16684995/16777216:ℚ) (9913017956182,9913017956185) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (9344963/16777216:ℚ) (3955432423446,3955432423473) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (10577981/16777216:ℚ) (4813986711618,4813986711645) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (15636419/16777216:ℚ) (8943916405087,8943916405097) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw134,pw610,![pw622,pw623,pw624,pw625]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw550.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw550 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw550.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw550 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010110 : Fin 3 → ℚ := ![(17111/524288:ℚ), (82423/1048576:ℚ), (-15028601/16777216:ℚ)]

private def mixed_1010010110 : ℚ := (1289/65536:ℚ)

private def form_1010010110 : CornerBilinear := cornerBilinearOf 2 shift_1010010110 mixed_1010010110

private theorem check_1010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010110) (cross:=mixed_1010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010110) (ps:=profiles) box_1010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt145 pt142 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw113,pw17,pw103] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_1010010111 : RayRectangle := box_101001011.half true true

private def box_10100101110 : RayRectangle := box_1010010111.half false false

private def box_101001011100 : RayRectangle := box_10100101110.half true false

private def pw626 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (32823289/33554432:ℚ) (9656848180604,9656848180610) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (17094649/33554432:ℚ) (3433845910902,3433845910930) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (19605511/33554432:ℚ) (4266920650803,4266920650830) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (31774713/33554432:ℚ) (9172478517528,9172478517536) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw610,pw626,![pw627,pw628,pw629,pw630]⟩

private def pw631 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (8214241/8388608:ℚ) (9672555793291,9672555793296) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (4544225/8388608:ℚ) (3784733608188,3784733608215) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (5155103/8388608:ℚ) (4622273428307,4622273428334) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (7952097/8388608:ℚ) (9187890774506,9187890774515) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw631,pw610,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower qLo qHi (33335835/33554432:ℚ) (9896941399039,9896941399043) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (17607195/33554432:ℚ) (3598453125114,3598453125141) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (20141541/33554432:ℚ) (4453296946765,4453296946792) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (31238683/33554432:ℚ) (8928439114212,8928439114221) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw631,pw626,![pw636,pw637,pw638,pw639]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw550.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw550 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw32.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001011100 : Fin 3 → ℚ := ![(18253/524288:ℚ), (9535/131072:ℚ), (-15084761/16777216:ℚ)]

private def mixed_101001011100 : ℚ := (383/16384:ℚ)

private def form_101001011100 : CornerBilinear := cornerBilinearOf 2 shift_101001011100 mixed_101001011100

private theorem check_101001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001011100) (cross:=mixed_101001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001011100) (ps:=profiles) box_101001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw550,pw18,pw90] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_101001011101 : RayRectangle := box_10100101110.half true true

private theorem check_101001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001011101) (main:=2) ![(208817/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(459345/1048576:ℚ), (192587/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101110 :=
  adaptiveCornerCheck_split box_10100101110 true check_101001011100 check_101001011101

private def box_10100101111 : RayRectangle := box_1010010111.half false true

private theorem check_10100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100101111) (main:=2) ![(455371/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw640 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (1972103/2097152:ℚ) (9071539619344,9071539619353) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (1447815/2097152:ℚ) (5558439044094,5558439044119) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (1566841/2097152:ℚ) (6299931854164,6299931854187) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (2103175/2097152:ℚ) (10045558189499,10045558189502) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw640,pw117,![pw641,pw642,pw643,pw644]⟩

private def pw645 := cornerPower qLo qHi (16722113/16777216:ℚ) (9947993604371,9947993604374) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (10430657/16777216:ℚ) (4708154360944,4708154360971) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (11589439/16777216:ℚ) (5563702705891,5563702705916) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (15673537/16777216:ℚ) (8977590452323,8977590452333) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw640,pw134,![pw645,pw646,pw647,pw648]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw18.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(14811/524288:ℚ), (187775/2097152:ℚ), (-7455703/8388608:ℚ)]

private def mixed_101001100 : ℚ := (1709/131072:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt142 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw31,pw125,pw104] (by decide +kernel) (gx:=gap73Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw649 := cornerPower qLo qHi (32496731/33554432:ℚ) (9505015491107,9505015491113) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (22010971/33554432:ℚ) (5125974281485,5125974281511) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (24126373/33554432:ℚ) (5928456995269,5928456995293) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw640,pw640,![pw649,pw650,pw651,pw649]⟩

private def pw652 := cornerPower qLo qHi (16762669/16777216:ℚ) (9986260770767,9986260770770) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (11519789/16777216:ℚ) (5510800117124,5510800117150) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (12597459/16777216:ℚ) (6349976420753,6349976420775) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (15714093/16777216:ℚ) (9014436874007,9014436874016) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw117,pw640,![pw652,pw653,pw654,pw655]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw17.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw17.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010 : Fin 3 → ℚ := ![(27603/1048576:ℚ), (97859/1048576:ℚ), (-14862725/16777216:ℚ)]

private def mixed_1010011010 : ℚ := (347/32768:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt152 pt139 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw125,pw320,pw162] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def box_101001101100 : RayRectangle := box_10100110110.half true false

private def pw656 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (32969917/33554432:ℚ) (9725311180621,9725311180626) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (21435581/33554432:ℚ) (4915221636486,4915221636512) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (23653187/33554432:ℚ) (5745227570963,5745227570987) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (31921341/33554432:ℚ) (9239656408122,9239656408130) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw640,pw656,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (33011017/33554432:ℚ) (9744533454264,9744533454269) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (22525257/33554432:ℚ) (5317095655679,5317095655705) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (24660663/33554432:ℚ) (6137888055131,6137888055154) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (31962441/33554432:ℚ) (9258518896912,9258518896920) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw661,pw640,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower qLo qHi (16741995/16777216:ℚ) (9966746760928,9966746760932) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (10974827/16777216:ℚ) (5103359990484,5103359990510) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (12093845/16777216:ℚ) (5952355576577,5952355576601) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (15693419/16777216:ℚ) (8995646924728,8995646924737) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw661,pw656,![pw666,pw667,pw668,pw669]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw17.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw161.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101100 : Fin 3 → ℚ := ![(459/16384:ℚ), (2901/32768:ℚ), (-14918407/16777216:ℚ)]

private def mixed_101001101100 : ℚ := (213/16384:ℚ)

private def form_101001101100 : CornerBilinear := cornerBilinearOf 2 shift_101001101100 mixed_101001101100

private theorem check_101001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101100) (cross:=mixed_101001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101100) (ps:=profiles) box_101001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt154 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw17,pw125,pw90] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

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

private def pw670 := cornerPower qLo qHi (32892743/33554432:ℚ) (9689255132166,9689255132171) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (19261255/33554432:ℚ) (4148781112940,4148781112967) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (21633209/33554432:ℚ) (4987240017937,4987240017964) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (31844167/33554432:ℚ) (9204276443841,9204276443850) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw134,pw631,![pw670,pw671,pw672,pw673]⟩

private def pw674 := cornerPower qLo qHi (16465223/16777216:ℚ) (9706863972311,9706863972316) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (10173767/16777216:ℚ) (4525699811105,4525699811132) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (11322041/16777216:ℚ) (5361620314453,5361620314478) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (15940935/16777216:ℚ) (9221554902702,9221554902710) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw656,pw134,![pw674,pw675,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (33406177/33554432:ℚ) (9930061468221,9930061468225) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (19774689/33554432:ℚ) (4325425611361,4325425611389) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (22168351/33554432:ℚ) (5184186229730,5184186229755) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (31309025/33554432:ℚ) (8960325285240,8960325285249) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw656,pw631,![pw678,pw679,pw680,pw681]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw18.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap79Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw113.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110000 : Fin 3 → ℚ := ![(16269/524288:ℚ), (10643/131072:ℚ), (-14999451/16777216:ℚ)]

private def mixed_101001110000 : ℚ := (285/16384:ℚ)

private def form_101001110000 : CornerBilinear := cornerBilinearOf 2 shift_101001110000 mixed_101001110000

private theorem check_101001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110000) (cross:=mixed_101001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110000) (ps:=profiles) box_101001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt157 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw18,pw17,pw90] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_101001110001 : RayRectangle := box_10100111000.half true true

private theorem check_101001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001110001) (main:=2) ![(494319/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(134555/262144:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111000 :=
  adaptiveCornerCheck_split box_10100111000 true check_101001110000 check_101001110001

private def box_10100111001 : RayRectangle := box_1010011100.half false true

private theorem check_10100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100111001) (main:=2) ![(267227/524288:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw682 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (15355159/16777216:ℚ) (8690274628457,8690274628468) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (13258007/16777216:ℚ) (6885743100809,6885743100830) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (14004969/16777216:ℚ) (7510677546974,7510677546992) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (17452311/16777216:ℚ) (10645234625706,10645234625714) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw117,pw682,![pw683,pw684,pw685,pw686]⟩

private def pw687 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw682,pw0,![pw687,pw687,pw688,pw689]⟩

private def pw690 := cornerPower qLo qHi (512043/524288:ℚ) (9632361260591,9632361260597) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (446507/524288:ℚ) (7752862946577,7752862946593) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (470997/524288:ℚ) (8437565934155,8437565934167) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw682,pw682,![pw690,pw691,pw692,pw690]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw125.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw111.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(40267/2097152:ℚ), (236969/2097152:ℚ), (-14591779/16777216:ℚ)]

private def mixed_10101000 : ℚ := (507/262144:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt160 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw112,pw90,pw91] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def box_1010100100 : RayRectangle := box_101010010.half true false

private def pw693 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (31644649/33554432:ℚ) (9113041006854,9113041006863) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (25353193/33554432:ℚ) (6413317727005,6413317727027) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (27075607/33554432:ℚ) (7117481802098,7117481802118) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (33741801/33554432:ℚ) (10088649239582,10088649239586) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw117,pw693,![pw694,pw695,pw696,pw697]⟩

private def pw698 := cornerPower qLo qHi (15870263/16777216:ℚ) (9156841700945,9156841700954) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (13773111/16777216:ℚ) (7314556073270,7314556073288) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (14538441/16777216:ℚ) (7969151280707,7969151280722) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (16918839/16777216:ℚ) (10134122786900,10134122786904) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw693,pw682,![pw698,pw699,pw700,pw701]⟩

private def pw702 := cornerPower qLo qHi (32674519/33554432:ℚ) (9587567652111,9587567652117) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (26383063/33554432:ℚ) (6831102511680,6831102511701) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (28142889/33554432:ℚ) (7567259727416,7567259727433) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw693,pw693,![pw702,pw703,pw704,pw702]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw125.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw44.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100100 : Fin 3 → ℚ := ![(5775/262144:ℚ), (110189/1048576:ℚ), (-1838503/2097152:ℚ)]

private def mixed_1010100100 : ℚ := (169/32768:ℚ)

private def form_1010100100 : CornerBilinear := cornerBilinearOf 2 shift_1010100100 mixed_1010100100

private theorem check_1010100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100100) (cross:=mixed_1010100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100100) (ps:=profiles) box_1010100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt163 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw55,pw111,pw104] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_1010100101 : RayRectangle := box_101010010.half true true

private def box_10101001010 : RayRectangle := box_1010100101.half false false

private def pw705 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (32159579/33554432:ℚ) (9349190855447,9349190855454) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (25868123/33554432:ℚ) (6620991839296,6620991839318) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (27609253/33554432:ℚ) (7341101492157,7341101492175) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (33208155/33554432:ℚ) (9836928517104,9836928517108) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw705,pw693,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (1034301/1048576:ℚ) (9785088723130,9785088723134) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (772157/1048576:ℚ) (6156976802910,6156976802933) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (833475/1048576:ℚ) (6949724874954,6949724874974) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (1001533/1048576:ℚ) (9298316565722,9298316565729) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw705,pw117,![pw710,pw711,pw712,pw713]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw125.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw125.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001010 : Fin 3 → ℚ := ![(12569/524288:ℚ), (26087/262144:ℚ), (-14784077/16777216:ℚ)]

private def mixed_10101001010 : ℚ := (247/32768:ℚ)

private def form_10101001010 : CornerBilinear := cornerBilinearOf 2 shift_10101001010 mixed_10101001010

private theorem check_10101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001010) (cross:=mixed_10101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001010) (ps:=profiles) box_10101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt139 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw320,pw55,pw162] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_10101001011 : RayRectangle := box_1010100101.half false true

private def box_101010010110 : RayRectangle := box_10101001011.half true false

private def pw714 := cornerPower qLo qHi (2039257/2097152:ℚ) (9565994120632,9565994120637) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (1580505/2097152:ℚ) (6387231556609,6387231556631) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (1696295/2097152:ℚ) (7144629944844,7144629944863) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw705,pw705,![pw714,pw715,pw716,pw714]⟩

private def pw717 := cornerPower qLo qHi (33142943/33554432:ℚ) (9806329202382,9806329202386) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (25802911/33554432:ℚ) (6594556541977,6594556541998) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (27674465/33554432:ℚ) (7368602771995,7368602772013) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (32094367/33554432:ℚ) (9319161053983,9319161053990) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw693,pw705,![pw717,pw718,pw719,pw720]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw320.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap87Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw320.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010010110 : Fin 3 → ℚ := ![(6091/262144:ℚ), (26515/262144:ℚ), (-14761571/16777216:ℚ)]

private def mixed_101010010110 : ℚ := (109/16384:ℚ)

private def form_101010010110 : CornerBilinear := cornerBilinearOf 2 shift_101010010110 mixed_101010010110

private theorem check_101010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010110) (cross:=mixed_101010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010110) (ps:=profiles) box_101010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt168 pt165 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw44,pw55,pw103] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_101010010111 : RayRectangle := box_10101001011.half true true

private def box_1010100101110 : RayRectangle := box_101010010111.half false false

private def pw721 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (16442763/16777216:ℚ) (9685885844246,9685885844251) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (12772747/16777216:ℚ) (6490587922181,6490587922203) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (13703797/16777216:ℚ) (7256298054473,7256298054492) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (16180619/16777216:ℚ) (9442279211543,9442279211550) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw721,pw705,![pw722,pw723,pw724,pw725]⟩

private def pw726 := cornerPower qLo qHi (33354981/33554432:ℚ) (9905952122244,9905952122248) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (24966373/33554432:ℚ) (6258923337086,6258923337109) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (26938139/33554432:ℚ) (7060291430847,7060291430867) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (31782117/33554432:ℚ) (9175866335477,9175866335486) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw721,pw117,![pw726,pw727,pw728,pw729]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (51/64:ℚ) pw320.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((51/64:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap89Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw125.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100101110 : Fin 3 → ℚ := ![(6355/262144:ℚ), (25759/262144:ℚ), (-7399723/8388608:ℚ)]

private def mixed_1010100101110 : ℚ := (65/8192:ℚ)

private def form_1010100101110 : CornerBilinear := cornerBilinearOf 2 shift_1010100101110 mixed_1010100101110

private theorem check_1010100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100101110) (cross:=mixed_1010100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100101110) (ps:=profiles) box_1010100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt167 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw320,pw55,pw103] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_1010100101111 : RayRectangle := box_101010010111.half false true

private theorem check_1010100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100101111) (main:=2) ![(364581/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010111 :=
  adaptiveCornerCheck_split box_101010010111 false check_1010100101110 check_1010100101111

private theorem check_10101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001011 :=
  adaptiveCornerCheck_split box_10101001011 true check_101010010110 check_101010010111

private theorem check_1010100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100101 :=
  adaptiveCornerCheck_split box_1010100101 false check_10101001010 check_10101001011

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_split box_101010010 true check_1010100100 check_1010100101

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def box_10101001100 : RayRectangle := box_1010100110.half false false

private def pw730 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (32255637/33554432:ℚ) (9393489994664,9393489994671) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (28061333/33554432:ℚ) (7532531991993,7532531992010) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (29610347/33554432:ℚ) (8202125324141,8202125324155) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (33304213/33554432:ℚ) (9882065697315,9882065697319) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw730,pw682,![pw731,pw732,pw733,pw734]⟩

private def pw735 := cornerPower qLo qHi (16594735/16777216:ℚ) (9828157390512,9828157390516) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (13449007/16777216:ℚ) (7043630479684,7043630479704) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (14338257/16777216:ℚ) (7795935810133,7795935810149) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (16070447/16777216:ℚ) (9340582861541,9340582861549) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw730,pw693,![pw735,pw736,pw737,pw738]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw44.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001100 : Fin 3 → ℚ := ![(11417/524288:ℚ), (110423/1048576:ℚ), (-7352283/8388608:ℚ)]

private def mixed_10101001100 : ℚ := (5/1024:ℚ)

private def form_10101001100 : CornerBilinear := cornerBilinearOf 2 shift_10101001100 mixed_10101001100

private theorem check_10101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001100) (cross:=mixed_10101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001100) (ps:=profiles) box_10101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt165 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw55,pw69,pw162] (by decide +kernel) (gx:=gap90Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_10101001101 : RayRectangle := box_1010100110.half false true

private def box_101010011010 : RayRectangle := box_10101001101.half true false

private def pw739 := cornerPower qLo qHi (16361045/16777216:ℚ) (9609700911191,9609700911197) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (13739605/16777216:ℚ) (7286373004700,7286373004719) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (14571947/16777216:ℚ) (7998280467477,7998280467492) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw730,pw730,![pw739,pw740,pw741,pw739]⟩

private def pw742 := cornerPower qLo qHi (2077321/2097152:ℚ) (9850538511701,9850538511705) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (1749641/2097152:ℚ) (7504013834000,7504013834018) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (1854839/2097152:ℚ) (8231594167406,8231594167420) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (2011785/2097152:ℚ) (9362547902880,9362547902887) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw682,pw730,![pw742,pw743,pw744,pw745]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw55.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap92Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw55.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011010 : Fin 3 → ℚ := ![(11105/524288:ℚ), (13993/131072:ℚ), (-3670791/4194304:ℚ)]

private def mixed_101010011010 : ℚ := (69/16384:ℚ)

private def form_101010011010 : CornerBilinear := cornerBilinearOf 2 shift_101010011010 mixed_101010011010

private theorem check_101010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011010) (cross:=mixed_101010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011010) (ps:=profiles) box_101010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt174 pt162 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw111,pw69,pw103] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_101010011011 : RayRectangle := box_10101001101.half true true

private def box_1010100110110 : RayRectangle := box_101010011011.half false false

private def pw746 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (32979613/33554432:ℚ) (9729844690886,9729844690891) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (27736733/33554432:ℚ) (7394897909153,7394897909171) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (29410659/33554432:ℚ) (8114627835321,8114627835336) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (32455325/33554432:ℚ) (9485827322910,9485827322917) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw746,pw730,![pw747,pw748,pw749,pw750]⟩

private def pw751 := cornerPower qLo qHi (33446949/33554432:ℚ) (9949277386490,9949277386494) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (27155493/33554432:ℚ) (7150794690930,7150794690949) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (28943323/33554432:ℚ) (7911212124258,7911212124274) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (31874085/33554432:ℚ) (9217986228025,9217986228033) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw746,pw693,![pw751,pw752,pw753,pw754]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw55.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap94Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw44.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110110 : Fin 3 → ℚ := ![(5809/262144:ℚ), (13633/131072:ℚ), (-3680511/4194304:ℚ)]

private def mixed_1010100110110 : ℚ := (11/2048:ℚ)

private def form_1010100110110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110110 mixed_1010100110110

private theorem check_1010100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110110) (cross:=mixed_1010100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110110) (ps:=profiles) box_1010100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt173 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw55,pw69,pw103] (by decide +kernel) (gx:=gap93Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_1010100110111 : RayRectangle := box_101010011011.half false true

private theorem check_1010100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100110111) (main:=2) ![(205699/262144:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011011 :=
  adaptiveCornerCheck_split box_101010011011 false check_1010100110110 check_1010100110111

private theorem check_10101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001101 :=
  adaptiveCornerCheck_split box_10101001101 true check_101010011010 check_101010011011

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_split box_1010100110 false check_10101001100 check_10101001101

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def box_101010011100 : RayRectangle := box_10101001110.half true false

private def box_1010100111000 : RayRectangle := box_101010011100.half false false

private def pw755 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (16465997/16777216:ℚ) (9707587203672,9707587203677) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (13320269/16777216:ℚ) (6937065902650,6937065902670) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (14204851/16777216:ℚ) (7681283909245,7681283909262) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (16203853/16777216:ℚ) (9463777654309,9463777654315) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw755,pw693,![pw756,pw757,pw758,pw759]⟩

private def pw760 := cornerPower qLo qHi (8350091/8388608:ℚ) (9927322907536,9927322907540) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (6515083/8388608:ℚ) (6699135307186,6699135307207) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (6985333/8388608:ℚ) (7481541091354,7481541091372) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (7956875/8388608:ℚ) (9196642135525,9196642135533) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw755,pw705,![pw760,pw761,pw762,pw763]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw44.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100111000 : Fin 3 → ℚ := ![(6073/262144:ℚ), (829/8192:ℚ), (-14760635/16777216:ℚ)]

private def mixed_1010100111000 : ℚ := (27/4096:ℚ)

private def form_1010100111000 : CornerBilinear := cornerBilinearOf 2 shift_1010100111000 mixed_1010100111000

private theorem check_1010100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100111000) (cross:=mixed_1010100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100111000) (ps:=profiles) box_1010100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt169 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw44,pw111,pw103] (by decide +kernel) (gx:=gap95Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_1010100111001 : RayRectangle := box_101010011100.half false true

private theorem check_1010100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100111001) (main:=2) ![(775449/1048576:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011100 :=
  adaptiveCornerCheck_split box_101010011100 false check_1010100111000 check_1010100111001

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

private def pw764 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (995021/1048576:ℚ) (9202675367681,9202675367689) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (929485/1048576:ℚ) (8260670165937,8260670165950) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (971059/1048576:ℚ) (8853901626871,8853901626881) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (1060557/1048576:ℚ) (10181701624624,10181701624628) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw682,pw764,![pw765,pw766,pw767,pw768]⟩

private def pw769 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw764,pw0,![pw769,pw769,pw770,pw771]⟩

private def pw772 := cornerPower qLo qHi (16435543/16777216:ℚ) (9679145765732,9679145765737) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (15386967/16777216:ℚ) (8718824062870,8718824062881) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (16070313/16777216:ℚ) (9340459417892,9340459417899) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw764,pw764,![pw772,pw773,pw774,pw772]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw111.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap97Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw112.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101000 : Fin 3 → ℚ := ![(9501/524288:ℚ), (60619/524288:ℚ), (-7273865/8388608:ℚ)]

private def mixed_1010101000 : ℚ := (7/8192:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt180 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw90,pw103,pw104] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def pw775 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (32355879/33554432:ℚ) (9439801028256,9439801028263) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (30258727/33554432:ℚ) (8488606282181,8488606282193) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (31607257/33554432:ℚ) (9095979767153,9095979767162) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (33404455/33554432:ℚ) (9929250188259,9929250188262) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw775,pw764,![pw776,pw777,pw778,pw779]⟩

private def pw780 := cornerPower qLo qHi (33285871/33554432:ℚ) (9873440991821,9873440991825) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (29091567/33554432:ℚ) (7975531290159,7975531290174) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (30677265/33554432:ℚ) (8675454829634,8675454829645) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (32237295/33554432:ℚ) (9385025231877,9385025231884) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw775,pw682,![pw780,pw781,pw782,pw783]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw111.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap99Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw111.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010010 : Fin 3 → ℚ := ![(10401/524288:ℚ), (1813/16384:ℚ), (-3656455/4194304:ℚ)]

private def mixed_10101010010 : ℚ := (11/4096:ℚ)

private def form_10101010010 : CornerBilinear := cornerBilinearOf 2 shift_10101010010 mixed_10101010010

private theorem check_10101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010010) (cross:=mixed_10101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010010) (ps:=profiles) box_10101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt162 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw69,pw90,pw162] (by decide +kernel) (gx:=gap98Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def pw784 := cornerPower qLo qHi (32820437/33554432:ℚ) (9655518305725,9655518305730) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (29674709/33554432:ℚ) (8230400632970,8230400632984) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (31142699/33554432:ℚ) (8884997092452,8884997092462) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw775,pw775,![pw784,pw785,pw786,pw784]⟩

private def pw787 := cornerPower qLo qHi (16667805/16777216:ℚ) (9896835524797,9896835524801) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (15094941/16777216:ℚ) (8458015685940,8458015685953) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (15838051/16777216:ℚ) (9127401532143,9127401532152) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (16143517/16777216:ℚ) (9407986125700,9407986125707) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw764,pw775,![pw787,pw788,pw789,pw790]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw69.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap101Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw69.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100110 : Fin 3 → ℚ := ![(10101/524288:ℚ), (7343/65536:ℚ), (-3650995/4194304:ℚ)]

private def mixed_101010100110 : ℚ := (17/8192:ℚ)

private def form_101010100110 : CornerBilinear := cornerBilinearOf 2 shift_101010100110 mixed_101010100110

private theorem check_101010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100110) (cross:=mixed_101010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100110) (ps:=profiles) box_101010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt185 pt182 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw112,pw90,pw103] (by decide +kernel) (gx:=gap100Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def box_1010101001110 : RayRectangle := box_101010100111.half false false

private def pw791 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (33078023/33554432:ℚ) (9775901864902,9775901864907) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (29932295/33554432:ℚ) (8343921484495,8343921484508) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (31409401/33554432:ℚ) (9005898532093,9005898532103) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (32553735/33554432:ℚ) (9531455413873,9531455413879) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw791,pw775,![pw792,pw793,pw794,pw795]⟩

private def pw796 := cornerPower qLo qHi (4192929/4194304:ℚ) (9994804586244,9994804586247) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (3668641/4194304:ℚ) (8087736590407,8087736590421) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (3867999/4194304:ℚ) (8795311795593,8795311795603) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (3996321/4194304:ℚ) (9262250394151,9262250394159) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw791,pw682,![pw796,pw797,pw798,pw799]⟩

private def gap102Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw69.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap103Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw111.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001110 : Fin 3 → ℚ := ![(5283/262144:ℚ), (14351/131072:ℚ), (-14642869/16777216:ℚ)]

private def mixed_1010101001110 : ℚ := (25/8192:ℚ)

private def form_1010101001110 : CornerBilinear := cornerBilinearOf 2 shift_1010101001110 mixed_1010101001110

private theorem check_1010101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001110) (cross:=mixed_1010101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001110) (ps:=profiles) box_1010101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt184 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw69,pw112,pw103] (by decide +kernel) (gx:=gap102Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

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

private def pw800 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw800,pw0,![pw801,pw801,pw802,pw803]⟩

private def pw804 := cornerPower qLo qHi (16693147/16777216:ℚ) (9920695548144,9920695548148) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (15644571/16777216:ℚ) (8951308028079,8951308028089) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (16336997/16777216:ℚ) (9587323491563,9587323491568) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (16168859/16777216:ℚ) (9431404551701,9431404551708) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw800,pw764,![pw804,pw805,pw806,pw807]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw112.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2375/131072:ℚ), (60619/524288:ℚ), (-3636925/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (7/8192:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt182 pt189 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw90,pw162,pw162] (by decide +kernel) (gx:=gap104Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw808 := cornerPower qLo qHi (32922643/33554432:ℚ) (9703218684456,9703218684461) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (31874067/33554432:ℚ) (9217977977345,9217977977353) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (33137645/33554432:ℚ) (9803844776538,9803844776543) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw800,pw800,![pw808,pw809,pw810,pw808]⟩

private def pw811 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw811,pw811,pw812,pw811]⟩

private def pw813 := cornerPower qLo qHi (2089867/2097152:ℚ) (9944998193402,9944998193406) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (2024331/2097152:ℚ) (9455258100549,9455258100555) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (2104437/2097152:ℚ) (10055113685077,10055113685081) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw0,pw800,![pw813,pw814,pw815,pw814]⟩

private def gap105Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw90.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap106Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw90.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9245/524288:ℚ), (61283/524288:ℚ), (-14526483/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (3/8192:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt191 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw103,pw162,pw103] (by decide +kernel) (gx:=gap105Cap) (gy:=gap106Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def box_10101010101100 : RayRectangle := box_1010101010110.half true false

private def pw816 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (33154365/33554432:ℚ) (9811686185990,9811686185994) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (31581501/33554432:ℚ) (9084234671614,9084234671623) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (32905923/33554432:ℚ) (9695409388672,9695409388678) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (32630077/33554432:ℚ) (9566907239593,9566907239599) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw800,pw816,![pw817,pw818,pw819,pw820]⟩

private def pw821 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (16590129/16777216:ℚ) (9823834149499,9823834149503) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (16065841/16777216:ℚ) (9336340061774,9336340061781) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (16702159/16777216:ℚ) (9929185644968,9929185644972) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (16327985/16777216:ℚ) (9578942503042,9578942503048) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw821,pw800,![pw822,pw823,pw824,pw825]⟩

private def pw826 := cornerPower qLo qHi (33411975/33554432:ℚ) (9932793239953,9932793239957) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (31839111/33554432:ℚ) (9201960299350,9201960299358) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (33172601/33554432:ℚ) (9820241212626,9820241212630) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (32363399/33554432:ℚ) (9443278599132,9443278599138) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw821,pw816,![pw826,pw827,pw828,pw829]⟩

private def gap107Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw90.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw830 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap108Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw830.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw830 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010101100 : Fin 3 → ℚ := ![(4839/262144:ℚ), (941/8192:ℚ), (-14559281/16777216:ℚ)]

private def mixed_10101010101100 : ℚ := (5/4096:ℚ)

private def form_10101010101100 : CornerBilinear := cornerBilinearOf 2 shift_10101010101100 mixed_10101010101100

private theorem check_10101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101100) (cross:=mixed_10101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101100) (ps:=profiles) box_10101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt191 pt194 pt195 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw90,pw103,pw103] (by decide +kernel) (gx:=gap107Cap) (gy:=gap108Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) hp (by decide +kernel) hx hy)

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

private def box_10101010110000 : RayRectangle := box_1010101011000.half true false

private def pw831 := cornerPower qLo qHi (33103241/33554432:ℚ) (9787717137312,9787717137316) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (30481801/33554432:ℚ) (8588006690099,8588006690111) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (31908471/33554432:ℚ) (9233752752530,9233752752538) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (32578953/33554432:ℚ) (9543160817843,9543160817849) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw764,pw791,![pw831,pw832,pw833,pw834]⟩

private def pw835 := cornerPower qLo qHi (16564345/16777216:ℚ) (9799645977992,9799645977996) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (15515769/16777216:ℚ) (8834783809079,8834783809090) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (16203655/16777216:ℚ) (9463594368490,9463594368497) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (16302201/16777216:ℚ) (9554978819168,9554978819173) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw816,pw764,![pw835,pw836,pw837,pw838]⟩

private def pw839 := cornerPower qLo qHi (33360837/33554432:ℚ) (9908708748488,9908708748492) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (30739397/33554432:ℚ) (8703320343554,8703320343565) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (32175163/33554432:ℚ) (9356372487436,9356372487443) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (32312261/33554432:ℚ) (9419639517319,9419639517326) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw816,pw791,![pw839,pw840,pw841,pw842]⟩

private def gap109Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw112.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw843 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap110Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw843.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw843 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010110000 : Fin 3 → ℚ := ![(1255/65536:ℚ), (29509/262144:ℚ), (-7297865/8388608:ℚ)]

private def mixed_10101010110000 : ℚ := (1/512:ℚ)

private def form_10101010110000 : CornerBilinear := cornerBilinearOf 2 shift_10101010110000 mixed_10101010110000

private theorem check_10101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110000) (cross:=mixed_10101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110000) (ps:=profiles) box_10101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt197 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw112,pw90,pw103] (by decide +kernel) (gx:=gap109Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_10101010110001 : RayRectangle := box_1010101011000.half true true

private theorem check_10101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010110001) (main:=2) ![(945701/1048576:ℚ), (447885/524288:ℚ), (1:ℚ)] ![(60739/65536:ℚ), (460929/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_split box_1010101011000 true check_10101010110000 check_10101010110001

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

private def pw844 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (33028311/33554432:ℚ) (9752625962098,9752625962103) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (28834007/33554432:ℚ) (7863906030060,7863906030075) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (30410537/33554432:ℚ) (8556205470913,8556205470925) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (32504023/33554432:ℚ) (9508396196343,9508396196349) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw844,pw682,![pw845,pw846,pw847,pw848]⟩

private def pw849 := cornerPower qLo qHi (16747331/16777216:ℚ) (9971782016391,9971782016394) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (14125891/16777216:ℚ) (7613719798005,7613719798022) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (14972093/16777216:ℚ) (8349175822639,8349175822652) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (15960899/16777216:ℚ) (9239866066250,9239866066258) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw844,pw730,![pw849,pw850,pw851,pw852]⟩

private def gap111Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw111.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100000 : Fin 3 → ℚ := ![(5509/262144:ℚ), (7007/65536:ℚ), (-1835091/2097152:ℚ)]

private def mixed_1010101100000 : ℚ := (33/8192:ℚ)

private def form_1010101100000 : CornerBilinear := cornerBilinearOf 2 shift_1010101100000 mixed_1010101100000

private theorem check_1010101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100000) (cross:=mixed_1010101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100000) (ps:=profiles) box_1010101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt175 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw111,pw112,pw103] (by decide +kernel) (gx:=gap111Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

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

private def box_1010110000000 : RayRectangle := box_101011000000.half false false

private def pw853 := cornerPower qLo qHi (33053625/33554432:ℚ) (9764475797111,9764475797115) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (23616441/33554432:ℚ) (5731087577418,5731087577442) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (25666631/33554432:ℚ) (6539438203649,6539438203670) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (32005049/33554432:ℚ) (9278088453446,9278088453454) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw117,pw661,![pw853,pw854,pw855,pw856]⟩

private def pw857 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (1026259/1048576:ℚ) (9664776140551,9664776140556) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (764115/1048576:ℚ) (6055651459437,6055651459460) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (825133/1048576:ℚ) (6839801705950,6839801705971) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (1009875/1048576:ℚ) (9421367168612,9421367168619) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw857,pw117,![pw858,pw859,pw860,pw861]⟩

private def pw862 := cornerPower qLo qHi (16655443/16777216:ℚ) (9885204139461,9885204139465) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (11936851/16777216:ℚ) (5830352308269,5830352308293) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (12966829/16777216:ℚ) (6647597374657,6647597374678) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (15869011/16777216:ℚ) (9155696781631,9155696781639) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw857,pw661,![pw862,pw863,pw864,pw865]⟩

private def gap112Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (49/64:ℚ) pw125.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((49/64:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap113Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw31.cert.values.hi

private theorem gap113 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000000 : Fin 3 → ℚ := ![(6677/262144:ℚ), (12467/131072:ℚ), (-14839541/16777216:ℚ)]

private def mixed_1010110000000 : ℚ := (39/4096:ℚ)

private def form_1010110000000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000000 mixed_1010110000000

private theorem check_1010110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000000) (cross:=mixed_1010110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000000) (ps:=profiles) box_1010110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt202 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw125,pw44,pw103] (by decide +kernel) (gx:=gap112Cap) (gy:=gap113Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) hp (by decide +kernel) hx hy)

private def box_1010110000001 : RayRectangle := box_101011000000.half false true

private theorem check_1010110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110000001) (main:=2) ![(42747/65536:ℚ), (618193/1048576:ℚ), (1:ℚ)] ![(709335/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000000 :=
  adaptiveCornerCheck_split box_101011000000 false check_1010110000000 check_1010110000001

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

private def box_101100000 : RayRectangle := box_10110000.half true false

private def box_1011000000 : RayRectangle := box_101100000.half false false

private def box_10110000000 : RayRectangle := box_1011000000.half false false

private def box_101100000000 : RayRectangle := box_10110000000.half true false

private def pw866 := cornerPower qLo qHi (16381557/16777216:ℚ) (9628803183177,9628803183183) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (7468661/16777216:ℚ) (2772821416295,2772821416322) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (8784267/16777216:ℚ) (3585937900014,3585937900042) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (15857269/16777216:ℚ) (9144961619709,9144961619718) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw7,pw556,![pw866,pw867,pw868,pw869]⟩

private def pw870 := cornerPower qLo qHi (32791925/33554432:ℚ) (9642227003586,9642227003592) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (16014709/33554432:ℚ) (3096429272885,3096429272913) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (18588299/33554432:ℚ) (3921397661127,3921397661154) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (31743349/33554432:ℚ) (9158132541953,9158132541961) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw626,pw7,![pw870,pw871,pw872,pw873]⟩

private def pw874 := cornerPower qLo qHi (16637217/16777216:ℚ) (9868064536111,9868064536115) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (7724321/16777216:ℚ) (2924759725651,2924759725678) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (9052895/16777216:ℚ) (3761293064152,3761293064180) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (15588641/16777216:ℚ) (8900640224399,8900640224409) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw626,pw556,![pw874,pw875,pw876,pw877]⟩

private def gap114Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap115Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw549.cert.values.hi

private theorem gap115 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_separated pw549 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000000 : Fin 3 → ℚ := ![(20603/524288:ℚ), (16563/262144:ℚ), (-948263/1048576:ℚ)]

private def mixed_101100000000 : ℚ := (509/16384:ℚ)

private def form_101100000000 : CornerBilinear := cornerBilinearOf 2 shift_101100000000 mixed_101100000000

private theorem check_101100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000000) (cross:=mixed_101100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000000) (ps:=profiles) box_101100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt205 pt206 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw16,pw550,pw90] (by decide +kernel) (gx:=gap114Cap) (gy:=gap115Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) hp (by decide +kernel) hx hy)

private def box_101100000001 : RayRectangle := box_10110000000.half true true

private theorem check_101100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100000001) (main:=2) ![(345901/1048576:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(192587/524288:ℚ), (157965/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000000 :=
  adaptiveCornerCheck_split box_10110000000 true check_101100000000 check_101100000001

private def box_10110000001 : RayRectangle := box_1011000000.half false true

private theorem check_10110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110000001) (main:=2) ![(190567/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_split box_1011000000 false check_10110000000 check_10110000001

private def box_1011000001 : RayRectangle := box_101100000.half false true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000001) (main:=2) ![(208817/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 false check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half true true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100001) (main:=2) ![(345901/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 true check_101100000 check_101100001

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

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def pw878 := cornerPower qLo qHi (33272875/33554432:ℚ) (9867331744549,9867331744553) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (543701/33554432:ℚ) (14531129359,14531129362) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (281557/33554432:ℚ) (5120671415,5120671418) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (33010731/33554432:ℚ) (9744399645035,9744399645039) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw3,pw222,![pw878,pw879,pw880,pw881]⟩

private def pw882 := cornerPower qLo qHi (16722089/16777216:ℚ) (9947970974900,9947970974903) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (186199/16777216:ℚ) (7976389569,7976389573) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (16459945/16777216:ℚ) (9701932700034,9701932700039) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw222,pw222,![pw882,pw883,pw883,pw884]⟩

private def shift_1100000000000000 : Fin 3 → ℚ := ![(-22479/65536:ℚ), (-27737/65536:ℚ), (-16309113/16777216:ℚ)]

private def mixed_1100000000000000 : ℚ := (4727/1024:ℚ)

private def form_1100000000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000000 mixed_1100000000000000

private theorem check_1100000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000000) (cross:=mixed_1100000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000000) (ps:=profiles) box_1100000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt208 pt84 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap43Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def box_11000000000000010 : RayRectangle := box_1100000000000001.half false false

private def pw885 := cornerPower qLo qHi (33373057/33554432:ℚ) (9914462046173,9914462046177) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (443519/33554432:ℚ) (10522350411,10522350415) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (312447/33554432:ℚ) (6039251431,6039251435) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (32979841/33554432:ℚ) (9729951305090,9729951305095) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw239,pw222,![pw885,pw886,pw887,pw888]⟩

private def pw889 := cornerPower qLo qHi (4184541/4194304:ℚ) (9963132260411,9963132260414) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (75299/4194304:ℚ) (17094657966,17094657969) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (26147/4194304:ℚ) (3197278040,3197278043) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (4102621/4194304:ℚ) (9655765903535,9655765903540) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw239,pw210,![pw889,pw890,pw891,pw892]⟩

private def gap116Cap : ℚ := 4*(pw249.cert.values.hi)

private theorem gap116 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_uniform pw249 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000010 : Fin 3 → ℚ := ![(-12475/16384:ℚ), (12547/131072:ℚ), (-8188567/8388608:ℚ)]

private def mixed_11000000000000010 : ℚ := (7627/256:ℚ)

private def form_11000000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000010 mixed_11000000000000010

private theorem check_11000000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000010) (cross:=mixed_11000000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000010) (ps:=profiles) box_11000000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt208 pt49 pt210 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap116Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_11000000000000011 : RayRectangle := box_1100000000000001.half false true

private def box_110000000000000110 : RayRectangle := box_11000000000000011.half true false

private def pw893 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (33426959/33554432:ℚ) (9939854349694,9939854349697) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (520689/33554432:ℚ) (13568474820,13568474824) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (258545/33554432:ℚ) (4473376510,4473376513) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (32902671/33554432:ℚ) (9693890768902,9693890768907) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw239,pw893,![pw894,pw895,pw896,pw897]⟩

private def pw898 := cornerPower qLo qHi (16751347/16777216:ℚ) (9975572287943,9975572287946) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (222477/16777216:ℚ) (10576361387,10576361391) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (156941/16777216:ℚ) (6083272469,6083272472) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (16423667/16777216:ℚ) (9668062943924,9668062943929) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw222,pw893,![pw898,pw899,pw900,pw901]⟩

private def gap117Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw250.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw250 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap118Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw240.cert.values.hi

private theorem gap118 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_separated pw240 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000110 : Fin 3 → ℚ := ![(3643/65536:ℚ), (2031/8192:ℚ), (-513317/524288:ℚ)]

private def mixed_110000000000000110 : ℚ := (-2307/128:ℚ)

private def form_110000000000000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000110 mixed_110000000000000110

private theorem check_110000000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000110) (cross:=mixed_110000000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000110) (ps:=profiles) box_110000000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt210 pt212 pt209 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap117Cap) (gy:=gap118Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) hp (by decide +kernel) hx hy)

private def box_110000000000000111 : RayRectangle := box_11000000000000011.half true true

private def box_1100000000000001110 : RayRectangle := box_110000000000000111.half false false

private def pw902 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (16732701/16777216:ℚ) (9957978825356,9957978825359) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (241123/16777216:ℚ) (12015346470,12015346474) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (142819/16777216:ℚ) (5238806728,5238806732) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (16437789/16777216:ℚ) (9681242286044,9681242286049) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw902,pw893,![pw903,pw904,pw905,pw906]⟩

private def pw907 := cornerPower qLo qHi (33517051/33554432:ℚ) (9982348628251,9982348628254) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (561669/33554432:ℚ) (15299581494,15299581498) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (233989/33554432:ℚ) (3818933232,3818933235) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (32796155/33554432:ℚ) (9644198455477,9644198455482) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw902,pw210,![pw907,pw908,pw909,pw910]⟩

private def pw911 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap119Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw250.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw250 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw912 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap120Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw912.cert.values.hi

private theorem gap120 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_separated pw912 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000001110 : Fin 3 → ℚ := ![(1165/32768:ℚ), (20727/65536:ℚ), (-8219215/8388608:ℚ)]

private def mixed_1100000000000001110 : ℚ := (-285/16:ℚ)

private def form_1100000000000001110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000001110 mixed_1100000000000001110

private theorem check_1100000000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001110) (cross:=mixed_1100000000000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001110) (ps:=profiles) box_1100000000000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt212 pt211 pt214 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap119Cap) (gy:=gap120Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) hp (by decide +kernel) hx hy)

private def box_1100000000000001111 : RayRectangle := box_110000000000000111.half false true

private theorem check_1100000000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000001111) (main:=2) ![(281/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000111 :=
  adaptiveCornerCheck_split box_110000000000000111 false check_1100000000000001110 check_1100000000000001111

private theorem check_11000000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000011 :=
  adaptiveCornerCheck_split box_11000000000000011 true check_110000000000000110 check_110000000000000111

private theorem check_1100000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_split box_1100000000000001 false check_11000000000000010 check_11000000000000011

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def box_11000000000000100 : RayRectangle := box_1100000000000010.half true false

private def pw913 := cornerPower qLo qHi (8345235/8388608:ℚ) (9918174095036,9918174095040) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (76141/8388608:ℚ) (5799539726,5799539729) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (108909/8388608:ℚ) (10227472753,10227472757) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (8246931/8388608:ℚ) (9733637709585,9733637709590) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw222,pw239,![pw913,pw914,pw915,pw916]⟩

private def pw917 := cornerPower qLo qHi (33498799/33554432:ℚ) (9973734185235,9973734185238) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (186705/33554432:ℚ) (2670257514,2670257517) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (579921/33554432:ℚ) (16095041998,16095042002) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (32843439/33554432:ℚ) (9666245961470,9666245961475) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw210,pw239,![pw917,pw918,pw919,pw920]⟩

private def shift_11000000000000100 : Fin 3 → ℚ := ![(-1653/8192:ℚ), (-46353/32768:ℚ), (-16327623/16777216:ℚ)]

private def mixed_11000000000000100 : ℚ := (39661/512:ℚ)

private def form_11000000000000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000100 mixed_11000000000000100

private theorem check_11000000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000100) (cross:=mixed_11000000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000100) (ps:=profiles) box_11000000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt216 pt85 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap44Cap) (gy:=gap116Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) hp (by decide +kernel) hx hy)

private def box_11000000000000101 : RayRectangle := box_1100000000000010.half true true

private def box_110000000000001010 : RayRectangle := box_11000000000000101.half false false

private def pw921 := cornerPower qLo qHi (8360609/8388608:ℚ) (9947149726552,9947149726555) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (60767/8388608:ℚ) (4056441472,4056441476) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (126303/8388608:ℚ) (12934823381,12934823385) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (8229537/8388608:ℚ) (9701119007553,9701119007558) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw893,pw239,![pw921,pw922,pw923,pw924]⟩

private def pw925 := cornerPower qLo qHi (16755289/16777216:ℚ) (9979293235817,9979293235820) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (152999/16777216:ℚ) (5842878875,5842878878) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (218535/16777216:ℚ) (10280883721,10280883724) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (16427609/16777216:ℚ) (9671741144734,9671741144740) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw893,pw222,![pw925,pw926,pw927,pw928]⟩

private def shift_110000000000001010 : Fin 3 → ℚ := ![(559/4096:ℚ), (6053/32768:ℚ), (-8213651/8388608:ℚ)]

private def mixed_110000000000001010 : ℚ := (-613/32:ℚ)

private def form_110000000000001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001010 mixed_110000000000001010

private theorem check_110000000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001010) (cross:=mixed_110000000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001010) (ps:=profiles) box_110000000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt216 pt209 pt218 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap118Cap) (gy:=gap117Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) hp (by decide +kernel) hx hy)

private def box_110000000000001011 : RayRectangle := box_11000000000000101.half false true

private def box_1100000000000010110 : RayRectangle := box_110000000000001011.half true false

private def pw929 := cornerPower qLo qHi (33477137/33554432:ℚ) (9963513878246,9963513878250) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (273903/33554432:ℚ) (4901800553,4901800557) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (470511/33554432:ℚ) (11555241270,11555241274) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (32887313/33554432:ℚ) (9686720072702,9686720072707) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw893,pw902,![pw929,pw930,pw931,pw932]⟩

private def pw933 := cornerPower qLo qHi (33536123/33554432:ℚ) (9991353021011,9991353021014) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (214917/33554432:ℚ) (3337473649,3337473652) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (542597/33554432:ℚ) (14484391455,14484391459) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (32815227/33554432:ℚ) (9653089080500,9653089080505) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw210,pw902,![pw933,pw934,pw935,pw936]⟩

private def shift_1100000000000010110 : Fin 3 → ℚ := ![(14419/65536:ℚ), (371/2048:ℚ), (-16442467/16777216:ℚ)]

private def mixed_1100000000000010110 : ℚ := (-2623/128:ℚ)

private def form_1100000000000010110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010110 mixed_1100000000000010110

private theorem check_1100000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010110) (cross:=mixed_1100000000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010110) (ps:=profiles) box_1100000000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt218 pt220 pt217 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap120Cap) (gy:=gap119Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) hp (by decide +kernel) hx hy)

private def box_1100000000000010111 : RayRectangle := box_110000000000001011.half true true

private theorem check_1100000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000010111) (main:=2) ![(213/262144:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001011 :=
  adaptiveCornerCheck_split box_110000000000001011 true check_1100000000000010110 check_1100000000000010111

private theorem check_11000000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000101 :=
  adaptiveCornerCheck_split box_11000000000000101 false check_110000000000001010 check_110000000000001011

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_split box_1100000000000010 true check_11000000000000100 check_11000000000000101

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def box_11000000000000110 : RayRectangle := box_1100000000000011.half false false

private def box_110000000000001100 : RayRectangle := box_11000000000000110.half true false

private def box_1100000000000011000 : RayRectangle := box_110000000000001100.half false false

private def pw937 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (4184747/4194304:ℚ) (9963909653245,9963909653248) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (42325/4194304:ℚ) (6859857503,6859857506) (by decide +kernel)

private def pw940 := cornerPower qLo qHi (50517/4194304:ℚ) (9080390799,9080390803) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (4111019/4194304:ℚ) (9687111753744,9687111753749) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw937,pw222,![pw938,pw939,pw940,pw941]⟩

private def pw942 := cornerPower qLo qHi (2096177/2097152:ℚ) (9992632254167,9992632254170) (by decide +kernel)

private def pw943 := cornerPower qLo qHi (25551/2097152:ℚ) (9247618408,9247618412) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (21455/2097152:ℚ) (7010741014,7010741017) (by decide +kernel)

private def pw945 := cornerPower qLo qHi (2051121/2097152:ℚ) (9654352156210,9654352156216) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw937,pw893,![pw942,pw943,pw944,pw945]⟩

private def gap121Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw240.cert.values.hi

private theorem gap121 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_separated pw240 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000011000 : Fin 3 → ℚ := ![(1825/16384:ℚ), (4095/16384:ℚ), (-8216729/8388608:ℚ)]

private def mixed_1100000000000011000 : ℚ := (-585/32:ℚ)

private def form_1100000000000011000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000011000 mixed_1100000000000011000

private theorem check_1100000000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000011000) (cross:=mixed_1100000000000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000011000) (ps:=profiles) box_1100000000000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt209 pt213 pt222 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap121Cap) (gy:=gap118Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) hp (by decide +kernel) hx hy)

private def box_1100000000000011001 : RayRectangle := box_110000000000001100.half false true

private theorem check_1100000000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000011001) (main:=2) ![(159/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001100 :=
  adaptiveCornerCheck_split box_110000000000001100 false check_1100000000000011000 check_1100000000000011001

private def box_110000000000001101 : RayRectangle := box_11000000000000110.half true true

private theorem check_110000000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000001101) (main:=2) ![(445/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000110 :=
  adaptiveCornerCheck_split box_11000000000000110 true check_110000000000001100 check_110000000000001101

private def box_11000000000000111 : RayRectangle := box_1100000000000011.half false true

private theorem check_11000000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000000111) (main:=2) ![(213/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_split box_1100000000000011 false check_11000000000000110 check_11000000000000111

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def box_1100000000000100 : RayRectangle := box_110000000000010.half false false

private def box_11000000000001000 : RayRectangle := box_1100000000000100.half true false

private def box_110000000000010000 : RayRectangle := box_11000000000001000.half false false

private def pw946 := cornerPower qLo qHi (33434449/33554432:ℚ) (9943384656268,9943384656272) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (644271/33554432:ℚ) (19016233462,19016233466) (by decide +kernel)

private def pw948 := cornerPower qLo qHi (185519/33554432:ℚ) (2643423074,2643423077) (by decide +kernel)

private def pw949 := cornerPower qLo qHi (32844625/33554432:ℚ) (9666799206452,9666799206458) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw249,pw210,![pw946,pw947,pw948,pw949]⟩

private def pw950 := cornerPower qLo qHi (33514851/33554432:ℚ) (9981310143156,9981310143159) (by decide +kernel)

private def pw951 := cornerPower qLo qHi (826013/33554432:ℚ) (28194925921,28194925925) (by decide +kernel)

private def pw952 := cornerPower qLo qHi (105117/33554432:ℚ) (1074315794,1074315797) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (32662883/33554432:ℚ) (9582156662468,9582156662474) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw249,pw251,![pw950,pw951,pw952,pw953]⟩

private def gap122Cap : ℚ := 4*(pw911.cert.values.hi)

private theorem gap122 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_uniform pw911 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000010000 : Fin 3 → ℚ := ![(-703/32768:ℚ), (55459/131072:ℚ), (-8231479/8388608:ℚ)]

private def mixed_110000000000010000 : ℚ := (-4789/256:ℚ)

private def form_110000000000010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000010000 mixed_110000000000010000

private theorem check_110000000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000010000) (cross:=mixed_110000000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000010000) (ps:=profiles) box_110000000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt55 pt224 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap122Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_110000000000010001 : RayRectangle := box_11000000000001000.half false true

private theorem check_110000000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000010001) (main:=2) ![(3/65536:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(81/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001000 :=
  adaptiveCornerCheck_split box_11000000000001000 false check_110000000000010000 check_110000000000010001

private def box_11000000000001001 : RayRectangle := box_1100000000000100.half true true

private theorem check_11000000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000001001) (main:=2) ![(0:ℚ), (323/131072:ℚ), (1:ℚ)] ![(81/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000100 :=
  adaptiveCornerCheck_split box_1100000000000100 true check_11000000000001000 check_11000000000001001

private def box_1100000000000101 : RayRectangle := box_110000000000010.half false true

private theorem check_1100000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000101) (main:=2) ![(147/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(121/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_split box_110000000000010 false check_1100000000000100 check_1100000000000101

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000011) (main:=2) ![(445/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def box_1100000000001000 : RayRectangle := box_110000000000100.half true false

private def box_11000000000010000 : RayRectangle := box_1100000000001000.half false false

private def box_110000000000100000 : RayRectangle := box_11000000000010000.half true false

private def box_1100000000001000000 : RayRectangle := box_110000000000100000.half false false

private def pw954 := cornerPower qLo qHi (16730037/16777216:ℚ) (9955466139844,9955466139847) (by decide +kernel)

private def pw955 := cornerPower qLo qHi (79947/16777216:ℚ) (2088562504,2088562507) (by decide +kernel)

private def pw956 := cornerPower qLo qHi (309323/16777216:ℚ) (17831478682,17831478686) (by decide +kernel)

private def pw957 := cornerPower qLo qHi (16435125/16777216:ℚ) (9678755603689,9678755603694) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw210,pw249,![pw954,pw955,pw956,pw957]⟩

private def pw958 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw959 := cornerPower qLo qHi (33464645/33554432:ℚ) (9957621809792,9957621809795) (by decide +kernel)

private def pw960 := cornerPower qLo qHi (89787/33554432:ℚ) (836808774,836808777) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (745147/33554432:ℚ) (23947044954,23947044958) (by decide +kernel)

private def pw962 := cornerPower qLo qHi (32809285/33554432:ℚ) (9650318826833,9650318826839) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw958,pw3,![pw959,pw960,pw961,pw962]⟩

private def pw963 := cornerPower qLo qHi (16753991/16777216:ℚ) (9978067966086,9978067966089) (by decide +kernel)

private def pw964 := cornerPower qLo qHi (55993/16777216:ℚ) (1187691935,1187691938) (by decide +kernel)

private def pw965 := cornerPower qLo qHi (350905/16777216:ℚ) (21777468443,21777468447) (by decide +kernel)

private def pw966 := cornerPower qLo qHi (16393543/16777216:ℚ) (9639971900974,9639971900979) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw958,pw249,![pw963,pw964,pw965,pw966]⟩

private def gap123Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw223.cert.values.hi

private theorem gap123 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap123Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001000000 : Fin 3 → ℚ := ![(10385/32768:ℚ), (5141/32768:ℚ), (-16463599/16777216:ℚ)]

private def mixed_1100000000001000000 : ℚ := (-1571/64:ℚ)

private def form_1100000000001000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001000000 mixed_1100000000001000000

private theorem check_1100000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001000000) (cross:=mixed_1100000000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001000000) (ps:=profiles) box_1100000000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt226 pt227 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap123Cap) (gy:=gap122Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) hp (by decide +kernel) hx hy)

private def box_1100000000001000001 : RayRectangle := box_110000000000100000.half false true

private theorem check_1100000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001000001) (main:=2) ![(965/524288:ℚ), (0:ℚ), (1:ℚ)] ![(43/16384:ℚ), (27/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100000 :=
  adaptiveCornerCheck_split box_110000000000100000 false check_1100000000001000000 check_1100000000001000001

private def box_110000000000100001 : RayRectangle := box_11000000000010000.half true true

private theorem check_110000000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000100001) (main:=2) ![⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(966065892,966065895),
    (260122948735,260122948755),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9646348579543,9646348579549),
    (9839129798638,9839129798644),
    (9896796331424,9896796331429)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010000 :=
  adaptiveCornerCheck_split box_11000000000010000 true check_110000000000100000 check_110000000000100001

private def box_11000000000010001 : RayRectangle := box_1100000000001000.half false true

private theorem check_11000000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010001) (main:=2) ![(323/131072:ℚ), (0:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000 :=
  adaptiveCornerCheck_split box_1100000000001000 false check_11000000000010000 check_11000000000010001

private def box_1100000000001001 : RayRectangle := box_110000000000100.half true true

private theorem check_1100000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001001) (main:=2) ![(1351/1048576:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_split box_110000000000100 true check_1100000000001000 check_1100000000001001

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000101) (main:=2) ![(1351/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000011) (main:=2) ![(1351/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001) (main:=2) ![(1/256:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)], ![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)], ![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]]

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


end HlawkaLowerHigh6QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)], ![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)], ![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh6QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

