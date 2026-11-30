-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_on_sorted_interior_band_chart_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T12:48:33.989744+00:00
-- url     : https://prove2.me/submissions/fad7172d-3e6f-4cfb-87fc-b8e15e19e43f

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

namespace HlawkaBroadInteriorFirstChart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(2728693/4194304:ℚ), (261939/4194304:ℚ), (-132909/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)] ![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)],
  cornerProfileOf 0 ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)] ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)],
  cornerProfileOf 0 ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)] ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)],
  cornerProfileOf 0 ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)] ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)],
  cornerProfileOf 0 ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)],
  cornerProfileOf 0 ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)] ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)],
  cornerProfileOf 0 ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)] ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)],
  cornerProfileOf 0 ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (6793967/8388608:ℚ) (7159300360603,7159300360622) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (9983249/8388608:ℚ) (13176335382404,13176335382431) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (9260721/16777216:ℚ) (3899066578561,3899066578588) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15905103/16777216:ℚ) (9188723102102,9188723102110) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17649329/16777216:ℚ) (10836332810104,10836332810112) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (9655569/16777216:ℚ) (4165823727445,4165823727473) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (15510255/16777216:ℚ) (8829808005494,8829808005505) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (18044177/16777216:ℚ) (11223079746090,11223079746102) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1332089/4194304:ℚ) (1623633185211,1623633185234) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2862215/4194304:ℚ) (5457118017939,5457118017964) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3429241/4194304:ℚ) (7267351611028,7267351611047) (by decide +kernel)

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

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw15 := cornerPower qLo qHi (15378773/33554432:ℚ) (2903822063842,2903822063870) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (26564267/33554432:ℚ) (6905613972539,6905613972559) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (40544597/33554432:ℚ) (13497617787139,13497617787169) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw15,pw16,pw15,pw17]⟩

private def pw18 := cornerPower qLo qHi (6724347/33554432:ℚ) (782596740353,782596740369) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (18441477/33554432:ℚ) (3872419125831,3872419125859) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (23501563/33554432:ℚ) (5686965117770,5686965117795) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (31890171/33554432:ℚ) (9225360675392,9225360675400) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw18,pw19,pw20,pw21]⟩

private def pw22 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_leaf box_00010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw24 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1430801/4194304:ℚ) (1818421903098,1818421903122) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (2763503/4194304:ℚ) (5161843718333,5161843718359) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (5625105/4194304:ℚ) (15923419082679,15923419082732) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw25,pw26,pw25,pw27]⟩

private def pw28 := cornerPower qLo qHi (1395991/16777216:ℚ) (194311456980,194311456988) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6992617/16777216:ℚ) (2497969942209,2497969942235) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (9784599/16777216:ℚ) (4254401290814,4254401290842) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (18173207/16777216:ℚ) (11350544798827,11350544798840) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw28,pw29,pw30,pw31]⟩

private def gap2Cap : ℚ := pw22.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_leaf box_00011 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw32 := cornerPower qLo qHi (14194229/33554432:ℚ) (2557394035500,2557394035527) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (27748811/33554432:ℚ) (7400002326772,7400002326790) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (39360053/33554432:ℚ) (12877959859572,12877959859596) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (6329499/33554432:ℚ) (711023545278,711023545294) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (18836325/33554432:ℚ) (4004651816610,4004651816637) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31495323/33554432:ℚ) (9044977039896,9044977039905) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (23106715/33554432:ℚ) (5536273750730,5536273750755) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw35,pw36,pw37,pw38]⟩

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw39 := cornerPower qLo qHi (1233377/4194304:ℚ) (1437112938803,1437112938824) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (2960927/4194304:ℚ) (5758410578958,5758410578982) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (5427681/4194304:ℚ) (15046779000414,15046779000458) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (1001143/16777216:ℚ) (114723190104,114723190111) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7387465/16777216:ℚ) (2725195038931,2725195038958) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (17778359/16777216:ℚ) (10962164646013,10962164646022) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (9389751/16777216:ℚ) (3985521232887,3985521232914) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw42,pw43,pw44,pw45]⟩

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw46 := cornerPower qLo qHi (1198567/16777216:ℚ) (152595495005,152595495012) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (7190041/16777216:ℚ) (2610670013014,2610670013041) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (13781479/16777216:ℚ) (7321600955703,7321600955721) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw46,pw47,pw48,pw48]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt9 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw49 := cornerPower qLo qHi (1535231/33554432:ℚ) (75304688952,75304688958) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (9923839/33554432:ℚ) (1450252429508,1450252429530) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (23630593/33554432:ℚ) (5736531795469,5736531795493) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32019201/33554432:ℚ) (9284591741390,9284591741398) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw49,pw50,pw51,pw52]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt7 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw53 := cornerPower qLo qHi (1930079/33554432:ℚ) (108235427775,108235427781) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (10318687/33554432:ℚ) (1542767075975,1542767075997) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (31624353/33554432:ℚ) (9103778874057,9103778874065) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (23235745/33554432:ℚ) (5585352922003,5585352922027) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw53,pw54,pw55,pw56]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt11 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw57 := cornerPower qLo qHi (467055/67108864:ℚ) (3807001962,3807001966) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (24698769/67108864:ℚ) (2050975728925,2050975728950) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (59187311/67108864:ℚ) (8194798333324,8194798333338) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (50798703/67108864:ℚ) (6431833929139,6431833929161) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (861903/67108864:ℚ) (10053709997,10053710001) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (24303921/67108864:ℚ) (1999251480659,1999251480683) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (51193551/67108864:ℚ) (6511251441519,6511251441540) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (59582159/67108864:ℚ) (8281615254713,8281615254727) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1732655/33554432:ℚ) (91220690899,91220690905) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (10121263/33554432:ℚ) (1496245841105,1496245841127) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (27627473/33554432:ℚ) (7348781430719,7348781430737) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw65,pw66,pw67,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw69.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw70 := cornerPower qLo qHi (7397675/67108864:ℚ) (303463008256,303463008267) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (15786283/67108864:ℚ) (1008906832834,1008906832853) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (51322581/67108864:ℚ) (6537281720580,6537281720602) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (59711189/67108864:ℚ) (8310058779371,8310058779384) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw70,pw71,pw72,pw73]⟩

private def gap4Cap : ℚ := pw68.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt13 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw74 := cornerPower qLo qHi (7792523/67108864:ℚ) (329532855301,329532855312) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (16181131/67108864:ℚ) (1049194752351,1049194752370) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (59316341/67108864:ℚ) (8223131563627,8223131563641) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (50927733/67108864:ℚ) (6457746726320,6457746726342) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw74,pw75,pw76,pw77]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt14 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw78 := cornerPower qLo qHi (11257833/134217728:ℚ) (196796585629,196796585637) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (36423657/134217728:ℚ) (1265422345122,1265422345142) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (114571287/134217728:ℚ) (7781423330798,7781423330814) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (106182679/134217728:ℚ) (6897953011797,6897953011818) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw22,pw68,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (19122563/134217728:ℚ) (455725824114,455725824127) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (27511171/134217728:ℚ) (811089972612,811089972628) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (106706557/134217728:ℚ) (6951971388136,6951971388156) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (115095165/134217728:ℚ) (7837892638398,7837892638414) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw24,pw68,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw87.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw88 := cornerPower qLo qHi (7595099/67108864:ℚ) (316398825935,316398825945) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (15983707/67108864:ℚ) (1028978019432,1028978019451) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (55319461/67108864:ℚ) (7362385603097,7362385603115) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw88,pw89,pw90,pw90]⟩

private def pw91 := cornerPower qLo qHi (19517411/134217728:ℚ) (470730063934,470730063947) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (27906019/134217728:ℚ) (829617802610,829617802626) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (114700317/134217728:ℚ) (7795317607618,7795317607634) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (106311709/134217728:ℚ) (6911243182011,6911243182031) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw68,pw24,![pw91,pw92,pw93,pw94]⟩

private def gap6Cap : ℚ := pw86.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw95 := cornerPower qLo qHi (34707609/268435456:ℚ) (390746638798,390746638810) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (59873433/268435456:ℚ) (927319454795,927319454813) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (225339239/268435456:ℚ) (7577710465833,7577710465850) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (216950631/268435456:ℚ) (7135498427051,7135498427071) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw68,pw86,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (42572339/268435456:ℚ) (540114562935,540114562949) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (50960947/268435456:ℚ) (718269248750,718269248765) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (217474509/268435456:ℚ) (7162827132867,7162827132886) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (225863117/268435456:ℚ) (7605651691289,7605651691306) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw24,pw86,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw104.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw104 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def pw105 := cornerPower qLo qHi (1465611/8388608:ℚ) (629679543994,629679544009) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (6922997/8388608:ℚ) (7375999059390,7375999059408) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw24,pw24,![pw105,pw105,pw106,pw106]⟩

private def gap8Cap : ℚ := pw103.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw103 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_leaf box_00111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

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

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw107 := cornerPower qLo qHi (5539803/33554432:ℚ) (575644361192,575644361206) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (19626021/33554432:ℚ) (4273997727395,4273997727423) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (47482843/33554432:ℚ) (17337699016313,17337699016380) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw107,pw108,pw109,pw107]⟩

private def pw110 := cornerPower qLo qHi (2324927/33554432:ℚ) (145374645998,145374646005) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (10713535/33554432:ℚ) (1637376266598,1637376266621) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (39618113/33554432:ℚ) (13012039346685,13012039346711) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (14452289/33554432:ℚ) (2631477796729,2631477796756) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw110,pw111,pw112,pw113]⟩

private def gap9Cap : ℚ := pw22.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_leaf box_01000 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt27 pt11 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw114 := cornerPower qLo qHi (606295/16777216:ℚ) (51811618512,51811618517) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (7782313/16777216:ℚ) (2959639091455,2959639091482) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (25772119/16777216:ℚ) (19746263442236,19746263442330) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw114,pw115,pw116,pw114]⟩

private def pw117 := cornerPower qLo qHi (1663035/8388608:ℚ) (769319187667,769319187684) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (10919877/8388608:ℚ) (15188760764296,15188760764342) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2531269/8388608:ℚ) (1497139356195,1497139356217) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw117,pw117,pw118,pw119]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw23.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt29 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw120 := cornerPower qLo qHi (1564323/8388608:ℚ) (698210300189,698210300204) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8921437/8388608:ℚ) (11025281423050,11025281423061) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4727133/8388608:ℚ) (4029010470182,4029010470210) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw120,pw120,pw121,pw122]⟩

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt28 pt14 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw123 := cornerPower qLo qHi (8187371/67108864:ℚ) (356387222391,356387222402) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (16575979/67108864:ℚ) (1090061911039,1090061911058) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (67310101/67108864:ℚ) (10047569382441,10047569382444) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (42144277/67108864:ℚ) (4783790459975,4783790460002) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (1514967/8388608:ℚ) (663618385720,663618385735) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (7922217/8388608:ℚ) (9133232497240,9133232497248) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (5825065/8388608:ℚ) (5609952412819,5609952412844) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw127,pw127,pw128,pw129]⟩

private def gap11Cap : ℚ := pw68.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt32 pt19 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half true false

private def box_0101010100 : RayRectangle := box_010101010.half false false

private def pw130 := cornerPower qLo qHi (19912259/134217728:ℚ) (485912929117,485912929130) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (28300867/134217728:ℚ) (848299622938,848299622955) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (122694077/134217728:ℚ) (8673775956481,8673775956492) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (97528253/134217728:ℚ) (6028347667795,6028347667819) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw22,pw68,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (1490289/8388608:ℚ) (646566775580,646566775594) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (7422607/8388608:ℚ) (8237311709272,8237311709286) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (6374031/8388608:ℚ) (6470717539697,6470717539719) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw134,pw134,pw135,pw136]⟩

private def gap12Cap : ℚ := pw86.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt34 pt23 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half false true

private def box_01010101010 : RayRectangle := box_0101010101.half true false

private def pw137 := cornerPower qLo qHi (43362035/268435456:ℚ) (556080013368,556080013382) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (51750643/268435456:ℚ) (735990257880,735990257896) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (233462029/268435456:ℚ) (8015190169385,8015190169400) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (208296205/268435456:ℚ) (6689641970178,6689641970199) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw68,pw86,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (51226765/268435456:ℚ) (724216478905,724216478921) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (42838157/268435456:ℚ) (545469488865,545469488878) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (225597299/268435456:ℚ) (7591469447399,7591469447416) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (217208691/268435456:ℚ) (7148955608949,7148955608968) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw24,pw86,![pw141,pw142,pw143,pw144]⟩

private def gap13Cap : ℚ := pw103.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw103 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_leaf box_01010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt36 pt26 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01010101011 : RayRectangle := box_0101010101.half true true

private def pw145 := cornerPower qLo qHi (27776989/134217728:ℚ) (823546221916,823546221933) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (19388381/134217728:ℚ) (465807197175,465807197188) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (114829347/134217728:ℚ) (7809221030476,7809221030492) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (106440739/134217728:ℚ) (6924542791147,6924542791167) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw24,pw68,![pw145,pw146,pw147,pw148]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw104.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw104 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_leaf box_01010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 true check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 false check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half true true

private def box_0101010110 : RayRectangle := box_010101011.half false false

private def pw149 := cornerPower qLo qHi (28171837/134217728:ℚ) (842177820031,842177820048) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (19783229/134217728:ℚ) (480931855167,480931855180) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (122823107/134217728:ℚ) (8688237939044,8688237939055) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (97657283/134217728:ℚ) (6040993444920,6040993444944) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw68,pw22,![pw149,pw150,pw151,pw152]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw87.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt33 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half false true

private def pw153 := cornerPower qLo qHi (16052101/67108864:ℚ) (1035965304336,1035965304355) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (7663493/67108864:ℚ) (320926543661,320926543671) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (59445371/67108864:ℚ) (8251500869820,8251500869834) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (51056763/67108864:ℚ) (6483697956199,6483697956221) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw153,pw154,pw155,pw156]⟩

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_leaf box_0101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt39 pt38 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 false check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 true check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def box_01010110 : RayRectangle := box_0101011.half false false

private def pw157 := cornerPower qLo qHi (16446949/67108864:ℚ) (1076643821009,1076643821028) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (8058341/67108864:ℚ) (347526350255,347526350266) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (67439131/67108864:ℚ) (10078113938981,10078113938985) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (42273307/67108864:ℚ) (4807024877418,4807024877444) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw157,pw158,pw159,pw160]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw69.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt31 pt33 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half false true

private def box_010101110 : RayRectangle := box_01010111.half false false

private def pw161 := cornerPower qLo qHi (36826263/134217728:ℚ) (1287663166794,1287663166814) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (11660439/134217728:ℚ) (208067497828,208067497836) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (130945897/134217728:ℚ) (9616397149192,9616397149198) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (89002857/134217728:ℚ) (5214747479395,5214747479421) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw68,pw13,![pw161,pw162,pw163,pw164]⟩

private theorem check_010101110 : CornerCheck form profiles criticalQ box_010101110 :=
  cornerCheck_leaf box_010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_010101111 : RayRectangle := box_01010111.half false true

private def box_0101011110 : RayRectangle := box_010101111.half true false

private def pw165 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16249525/67108864:ℚ) (1056232286000,1056232286019) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (7860917/67108864:ℚ) (334128746242,334128746253) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (63442251/67108864:ℚ) (9147972472349,9147972472358) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (46665035/67108864:ℚ) (5622267114405,5622267114430) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw68,pw165,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (36431415/134217728:ℚ) (1265849561380,1265849561400) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (11265591/134217728:ℚ) (197011576016,197011576024) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (122952137/134217728:ℚ) (8702708811570,8702708811582) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (97786313/134217728:ℚ) (6053648999538,6053648999562) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw24,pw165,![pw170,pw171,pw172,pw173]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw69.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101011110 : CornerCheck form profiles criticalQ box_0101011110 :=
  cornerCheck_leaf box_0101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt43 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_0101011111 : RayRectangle := box_010101111.half true true

private def pw174 := cornerPower qLo qHi (10189657/33554432:ℚ) (1512302750179,1512302750201) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1801049/33554432:ℚ) (96993362868,96993362874) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (31753383/33554432:ℚ) (9162721218196,9162721218205) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (23364775/33554432:ℚ) (5634591779143,5634591779168) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap18Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw178.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw178 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101011111 : CornerCheck form profiles criticalQ box_0101011111 :=
  cornerCheck_leaf box_0101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt42 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_010101111 : CornerCheck form profiles criticalQ box_010101111 :=
  cornerCheck_split box_010101111 true check_0101011110 check_0101011111

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_split box_01010111 false check_010101110 check_010101111

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 false check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def box_010110 : RayRectangle := box_01011.half false false

private def pw179 := cornerPower qLo qHi (10584505/33554432:ℚ) (1606231125857,1606231125879) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2195897/33554432:ℚ) (132796243882,132796243889) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (39747143/33554432:ℚ) (13079271122319,13079271122345) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (14581319/33554432:ℚ) (2668811747584,2668811747611) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw179,pw180,pw181,pw182]⟩

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt30 pt31 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half false true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw183 := cornerPower qLo qHi (25101375/67108864:ℚ) (2104216638156,2104216638181) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (64449/67108864:ℚ) (164920515,164920518) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (75561921/67108864:ℚ) (12068747089446,12068747089464) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33618881/67108864:ℚ) (3343486648608,3343486648636) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw183,pw184,pw185,pw186]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt46 pt41 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half false true

private def box_01011110 : RayRectangle := box_0101111.half true false

private def box_010111100 : RayRectangle := box_01011110.half false false

private def pw187 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (10387081/33554432:ℚ) (1559005850984,1559005851007) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1998473/33554432:ℚ) (114377116181,114377116187) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (35750263/33554432:ℚ) (11056889938207,11056889938217) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (18973047/33554432:ℚ) (4050820348992,4050820349020) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw22,pw187,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (45480689/134217728:ℚ) (1799263668375,1799263668399) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3537649/134217728:ℚ) (31419076412,31419076416) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (139068687/134217728:ℚ) (10578870089835,10578870089842) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (80348431/134217728:ℚ) (4434236693447,4434236693474) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw68,pw187,![pw192,pw193,pw194,pw195]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw23.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010111100 : CornerCheck form profiles criticalQ box_010111100 :=
  cornerCheck_leaf box_010111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_010111101 : RayRectangle := box_01011110.half false true

private def pw196 := cornerPower qLo qHi (24706527/67108864:ℚ) (2051996889112,2051996889137) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (459297/67108864:ℚ) (3707263220,3707263223) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (67568161/67108864:ℚ) (10108692700067,10108692700071) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (42402337/67108864:ℚ) (4830300816312,4830300816339) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw24,pw187,![pw196,pw197,pw198,pw199]⟩

private theorem check_010111101 : CornerCheck form profiles criticalQ box_010111101 :=
  cornerCheck_leaf box_010111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt49 pt45 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_01011110 : CornerCheck form profiles criticalQ box_01011110 :=
  cornerCheck_split box_01011110 false check_010111100 check_010111101

private def box_01011111 : RayRectangle := box_0101111.half true true

private def pw200 := cornerPower qLo qHi (7258435/16777216:ℚ) (2650139604845,2650139604872) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1130173/16777216:ℚ) (139026506110,139026506117) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (17907389/16777216:ℚ) (11088531837718,11088531837729) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (9518781/16777216:ℚ) (4072673652567,4072673652595) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw204.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw204 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011111 : CornerCheck form profiles criticalQ box_01011111 :=
  cornerCheck_leaf box_01011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_0101111 : CornerCheck form profiles criticalQ box_0101111 :=
  cornerCheck_split box_0101111 true check_01011110 check_01011111

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 false check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw205 := cornerPower qLo qHi (1860459/8388608:ℚ) (919017750111,919017750129) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (14916757/8388608:ℚ) (24900959476666,24900959476822) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw205,pw205,pw206,pw205]⟩

private def pw207 := cornerPower qLo qHi (7653283/16777216:ℚ) (2882242164941,2882242164968) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (735325/16777216:ℚ) (70346037397,70346037402) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (25901149/16777216:ℚ) (19903183888048,19903183888143) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw207,pw208,pw209,pw208]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt52 pt30 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw210 := cornerPower qLo qHi (19238931/33554432:ℚ) (4141162433913,4141162433941) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (5926893/33554432:ℚ) (640686522930,640686522944) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (47869933/33554432:ℚ) (17562251990788,17562251990857) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw210,pw211,pw212,pw211]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt53 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def box_0111100 : RayRectangle := box_011110.half false false

private def pw213 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (7455859/16777216:ℚ) (2765292055110,2765292055137) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (932749/16777216:ℚ) (102551784127,102551784133) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (21904269/16777216:ℚ) (15259936047778,15259936047824) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (5127053/16777216:ℚ) (1527491300425,1527491300448) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (33755801/67108864:ℚ) (3365094866513,3365094866540) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8187239/67108864:ℚ) (356378115534,356378115545) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (83684711/67108864:ℚ) (14188758113278,14188758113314) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (24964455/67108864:ℚ) (2086053751513,2086053751538) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw22,pw213,![pw218,pw219,pw220,pw221]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111100 : CornerCheck form profiles criticalQ box_0111100 :=
  cornerCheck_leaf box_0111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt55 pt47 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_0111101 : RayRectangle := box_011110.half false true

private def pw222 := cornerPower qLo qHi (18844083/33554432:ℚ) (4007266322738,4007266322766) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6321741/33554432:ℚ) (709642755165,709642755181) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (39876173/33554432:ℚ) (13146630688975,13146630689002) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (14710349/33554432:ℚ) (2706339454098,2706339454125) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw24,pw213,![pw222,pw223,pw224,pw225]⟩

private theorem check_0111101 : CornerCheck form profiles criticalQ box_0111101 :=
  cornerCheck_leaf box_0111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt56 pt51 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_split box_011110 false check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half true true

private def pw226 := cornerPower qLo qHi (724103/1048576:ℚ) (5560818457072,5560818457097) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (324473/1048576:ℚ) (1558067485602,1558067485625) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1373049/1048576:ℚ) (15331234064949,15331234064996) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw226,pw227,pw228,pw227]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw229.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw229 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 true check_011110 check_011111

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw230 := cornerPower qLo qHi (1790839/16777216:ℚ) (288369964069,288369964079) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (6597769/16777216:ℚ) (2278130388847,2278130388873) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (26956663/16777216:ℚ) (21203963944436,21203963944546) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw230,pw231,pw230,pw232]⟩

private def pw233 := cornerPower qLo qHi (1268187/8388608:ℚ) (500642601099,500642601112) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (2926117/8388608:ℚ) (1883826858482,1883826858506) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (11314725/8388608:ℚ) (16068390579903,16068390579957) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw233,pw233,pw234,pw235]⟩

private def gap24Cap : ℚ := pw13.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def pw236 := cornerPower qLo qHi (1070763/8388608:ℚ) (382867939706,382867939718) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (15706453/8388608:ℚ) (27022474296893,27022474297077) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw236,pw236,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (6468739/16777216:ℚ) (2207921341193,2207921341219) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1919869/16777216:ℚ) (321988045930,321988045941) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (27085693/16777216:ℚ) (21365053652563,21365053652675) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw238,pw239,pw239,pw240]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def box_101000 : RayRectangle := box_10100.half false false

private def pw241 := cornerPower qLo qHi (1140383/33554432:ℚ) (47007473642,47007473647) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (9528991/33554432:ℚ) (1359866533459,1359866533481) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (15636833/33554432:ℚ) (2981430578317,2981430578344) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (40802657/33554432:ℚ) (13634035524908,13634035524939) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (1366899/8388608:ℚ) (563797688035,563797688049) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (4924557/8388608:ℚ) (4298947533130,4298947533157) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (9118861/8388608:ℚ) (11414476359203,11414476359216) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw245,pw245,pw246,pw247]⟩

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_leaf box_101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt13 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_101001 : RayRectangle := box_10100.half false true

private def pw248 := cornerPower qLo qHi (9399961/33554432:ℚ) (1330797378860,1330797378881) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1011353/33554432:ℚ) (38861032773,38861032778) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15765863/33554432:ℚ) (3020517484027,3020517484055) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (40931687/33554432:ℚ) (13702434089629,13702434089661) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw248,pw249,pw250,pw251]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 false check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half true true

private def box_101010 : RayRectangle := box_10101.half false false

private def box_1010100 : RayRectangle := box_101010.half true false

private def box_10101000 : RayRectangle := box_1010100.half false false

private def pw252 := cornerPower qLo qHi (7002827/67108864:ℚ) (278194807455,278194807464) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (15391435/67108864:ℚ) (969204122991,969204123010) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (43328821/67108864:ℚ) (4998645585933,4998645585959) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (68494645/67108864:ℚ) (10329261851171,10329261851176) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (1416255/8388608:ℚ) (596402816914,596402816928) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (5923777/8388608:ℚ) (5761374621627,5761374621652) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (8020929/8388608:ℚ) (9314259709576,9314259709583) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw256,pw256,pw257,pw258]⟩

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_leaf box_10101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt18 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_10101001 : RayRectangle := box_1010100.half false true

private def pw259 := cornerPower qLo qHi (15262405/67108864:ℚ) (956357812448,956357812466) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (6873797/67108864:ℚ) (270114414295,270114414304) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (43457851/67108864:ℚ) (5022259235141,5022259235167) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (68623675/67108864:ℚ) (10360119406341,10360119406346) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw259,pw260,pw261,pw262]⟩

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_leaf box_10101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt64 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 false check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half true true

private def box_10101010 : RayRectangle := box_1010101.half false false

private def box_101010100 : RayRectangle := box_10101010.half true false

private def pw263 := cornerPower qLo qHi (26987293/134217728:ℚ) (786746805718,786746805734) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (18598685/134217728:ℚ) (436096770978,436096770990) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (98841827/134217728:ℚ) (6157542662525,6157542662548) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (124007651/134217728:ℚ) (8821419320577,8821419320587) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw22,pw68,![pw263,pw264,pw265,pw266]⟩

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_leaf box_101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt21 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_101010101 : RayRectangle := box_10101010.half true true

private def box_1010101010 : RayRectangle := box_101010101.half false false

private def box_10101010100 : RayRectangle := box_1010101010.half true false

private def pw267 := cornerPower qLo qHi (1440933/8388608:ℚ) (612957834178,612957834192) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (6423387/8388608:ℚ) (6550311228746,6550311228768) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7471963/8388608:ℚ) (8324294034973,8324294034986) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw267,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (50437069/268435456:ℚ) (706601439933,706601439948) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (42048461/268435456:ℚ) (529618197749,529618197762) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (209609779/268435456:ℚ) (6756629607642,6756629607663) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (234775603/268435456:ℚ) (8086785494185,8086785494200) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw68,pw86,![pw270,pw271,pw272,pw273]⟩

private theorem check_10101010100 : CornerCheck form profiles criticalQ box_10101010100 :=
  cornerCheck_leaf box_10101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt25 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_10101010101 : RayRectangle := box_1010101010.half true true

private def pw274 := cornerPower qLo qHi (27382141/134217728:ℚ) (805068910626,805068910643) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (18993533/134217728:ℚ) (450861657015,450861657027) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (106835587/134217728:ℚ) (6965299852083,6965299852103) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (115224195/134217728:ℚ) (7851824022804,7851824022820) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw68,pw24,![pw274,pw275,pw276,pw277]⟩

private theorem check_10101010101 : CornerCheck form profiles criticalQ box_10101010101 :=
  cornerCheck_leaf box_10101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt26 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_split box_1010101010 true check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half false true

private def pw278 := cornerPower qLo qHi (15657253/67108864:ℚ) (995867955015,995867955034) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (7268645/67108864:ℚ) (295116715933,295116715943) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (51451611/67108864:ℚ) (6563350309343,6563350309365) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (59840219/67108864:ℚ) (8338538280715,8338538280728) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw278,pw279,pw280,pw281]⟩

private theorem check_1010101011 : CornerCheck form profiles criticalQ box_1010101011 :=
  cornerCheck_leaf box_1010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt72 pt69 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_101010101 : CornerCheck form profiles criticalQ box_101010101 :=
  cornerCheck_split box_101010101 false check_1010101010 check_1010101011

private theorem check_10101010 : CornerCheck form profiles criticalQ box_10101010 :=
  cornerCheck_split box_10101010 true check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half false true

private def box_101010110 : RayRectangle := box_10101011.half true false

private def pw282 := cornerPower qLo qHi (34852023/134217728:ℚ) (1179980041857,1179980041877) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (9686199/134217728:ℚ) (155066243310,155066243317) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (90977097/134217728:ℚ) (5399269517252,5399269517277) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (132920137/134217728:ℚ) (9847202760830,9847202760834) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw68,![pw282,pw283,pw284,pw285]⟩

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_leaf box_101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt69 pt68 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_101010111 : RayRectangle := box_10101011.half true true

private def pw286 := cornerPower qLo qHi (9794809/33554432:ℚ) (1420479889996,1420479890017) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1406201/33554432:ℚ) (65522916107,65522916113) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (23759623/33554432:ℚ) (5786257046156,5786257046180) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (32148231/33554432:ℚ) (9343962595613,9343962595621) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw286,pw287,pw288,pw289]⟩

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_leaf box_101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 true check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 false check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 true check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half false true

private def box_1010110 : RayRectangle := box_101011.half true false

private def pw290 := cornerPower qLo qHi (23127135/67108864:ℚ) (1848010086590,1848010086614) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2038689/67108864:ℚ) (39348853587,39348853591) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (35593121/67108864:ℚ) (3659986041108,3659986041136) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (77536161/67108864:ℚ) (12572331767152,12572331767174) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw290,pw291,pw292,pw293]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt68 pt65 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half true true

private def pw294 := cornerPower qLo qHi (6863587/16777216:ℚ) (2425309023737,2425309023763) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1525021/16777216:ℚ) (223537402187,223537402196) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (9913629/16777216:ℚ) (4343664791605,4343664791632) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (18302237/16777216:ℚ) (11478540348700,11478540348714) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw294,pw295,pw296,pw297]⟩

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_leaf box_1010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 false check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw298 := cornerPower qLo qHi (17264691/33554432:ℚ) (3488140400874,3488140400902) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (7901133/33554432:ℚ) (1010526318241,1010526318260) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (49844173/33554432:ℚ) (18724006905621,18724006905703) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw298,pw299,pw299,pw300]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt65 pt62 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw301 := cornerPower qLo qHi (674747/1048576:ℚ) (4972155956916,4972155956942) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (373829/1048576:ℚ) (1950080869924,1950080869948) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (1422405/1048576:ℚ) (16213846420637,16213846420693) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw301,pw302,pw302,pw303]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def pw304 := cornerPower qLo qHi (50831917/268435456:ℚ) (715388949403,715388949419) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (42443309/268435456:ℚ) (537522277945,537522277959) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (217603539/268435456:ℚ) (7169564049160,7169564049180) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (225992147/268435456:ℚ) (7612539377564,7612539377581) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw86,pw24,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower qLo qHi (27579565/134217728:ℚ) (814288223382,814288223399) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (19190957/134217728:ℚ) (458311942396,458311942409) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (110832467/134217728:ℚ) (7382809267601,7382809267619) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw308,pw309,pw310,pw310]⟩

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_leaf box_110000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt37 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw311 := cornerPower qLo qHi (59091495/268435456:ℚ) (908197978416,908197978434) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (33925671/268435456:ℚ) (376886052367,376886052379) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (217732569/268435456:ℚ) (7176303302618,7176303302637) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (226121177/268435456:ℚ) (7619429364599,7619429364616) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw68,pw86,![pw311,pw312,pw313,pw314]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt81 pt72 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw315 := cornerPower qLo qHi (15854677/67108864:ℚ) (1015843611283,1015843611302) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (7466069/67108864:ℚ) (307921816536,307921816546) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (55448491/67108864:ℚ) (7389621795107,7389621795125) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw315,pw316,pw317,pw317]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt38 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw318 := cornerPower qLo qHi (35641719/134217728:ℚ) (1222636556581,1222636556601) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (10475895/134217728:ℚ) (175576271558,175576271566) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (106964617/134217728:ℚ) (6978637735715,6978637735735) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (115353225/134217728:ℚ) (7865764535967,7865764535983) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw22,pw68,![pw318,pw319,pw320,pw321]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt83 pt73 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw322 := cornerPower qLo qHi (36036567/134217728:ℚ) (1244173816328,1244173816349) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (10870743/134217728:ℚ) (186180051080,186180051088) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (114958377/134217728:ℚ) (7823133595106,7823133595121) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (106569769/134217728:ℚ) (6937851834455,6937851834475) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw68,pw22,![pw322,pw323,pw324,pw325]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt40 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw326 := cornerPower qLo qHi (9992233/33554432:ℚ) (1466125999222,1466125999244) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (1603625/33554432:ℚ) (80690779678,80690779684) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (27756503/33554432:ℚ) (7403253805766,7403253805784) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw326,pw327,pw328,pw328]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw329 := cornerPower qLo qHi (43506449/134217728:ℚ) (1677054583377,1677054583401) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1563409/134217728:ℚ) (8611899092,8611899096) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (99099887/134217728:ℚ) (6183042519232,6183042519255) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (124265711/134217728:ℚ) (8850532782324,8850532782334) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw13,pw68,![pw329,pw330,pw331,pw332]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt84 pt75 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw333 := cornerPower qLo qHi (23916831/67108864:ℚ) (1949018414092,1949018414117) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (1248993/67108864:ℚ) (18099491246,18099491250) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (51580641/67108864:ℚ) (6589457167905,6589457167927) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (59969249/67108864:ℚ) (8367053726530,8367053726543) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw333,pw334,pw335,pw336]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw337 := cornerPower qLo qHi (10090945/33554432:ℚ) (1489148315512,1489148315534) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (1702337/33554432:ℚ) (88703784855,88703784861) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (29754943/33554432:ℚ) (8265699041208,8265699041222) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (25560639/33554432:ℚ) (6496687970788,6496687970810) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw68,pw165,![pw337,pw338,pw339,pw340]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt44 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw341 := cornerPower qLo qHi (44690993/134217728:ℚ) (1749999610027,1749999610051) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (2747953/134217728:ℚ) (21053020121,21053020124) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (123081167/134217728:ℚ) (8717188570188,8717188570199) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (97915343/134217728:ℚ) (6066314326293,6066314326317) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw68,pw13,![pw341,pw342,pw343,pw344]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw345 := cornerPower qLo qHi (24311679/67108864:ℚ) (2000263061024,2000263061049) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (854145/67108864:ℚ) (9910659144,9910659147) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (59574401/67108864:ℚ) (8279906219382,8279906219395) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (51185793/67108864:ℚ) (6509687578434,6509687578456) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw345,pw346,pw347,pw348]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt90 pt86 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw349 := cornerPower qLo qHi (7061011/16777216:ℚ) (2536804951684,2536804951711) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1327597/16777216:ℚ) (179440430286,179440430294) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (13910509/16777216:ℚ) (7430545634016,7430545634034) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw349,pw350,pw351,pw351]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt91 pt88 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw352 := cornerPower qLo qHi (31781561/67108864:ℚ) (3058537304265,3058537304292) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (10161479/67108864:ℚ) (501893239700,501893239713) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (43715911/67108864:ℚ) (5069609626863,5069609626889) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (68881735/67108864:ℚ) (10421936364966,10421936364971) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw352,pw353,pw354,pw355]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt88 pt77 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw356 := cornerPower qLo qHi (18054387/33554432:ℚ) (3744382183002,3744382183030) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (7111437/33554432:ℚ) (855192956357,855192956374) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (23888653/33554432:ℚ) (5836140511848,5836140511872) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (32277261/33554432:ℚ) (9403473004928,9403473004935) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw356,pw357,pw358,pw359]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw360 := cornerPower qLo qHi (53345419/134217728:ℚ) (2316782766717,2316782766742) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (5374837/134217728:ℚ) (60968110576,60968110581) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (131203957/134217728:ℚ) (9646451708843,9646451708848) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (89260917/134217728:ℚ) (5238732329783,5238732329809) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw68,pw187,![pw360,pw361,pw362,pw363]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt50 pt90 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw364 := cornerPower qLo qHi (7159723/16777216:ℚ) (2593243764762,2593243764789) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1228885/16777216:ℚ) (158758451738,158758451745) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (15908949/16777216:ℚ) (9192245007313,9192245007321) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (11714645/16777216:ℚ) (5659270975241,5659270975266) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw22,pw187,![pw364,pw365,pw366,pw367]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt95 pt91 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw368 := cornerPower qLo qHi (32966105/67108864:ℚ) (3241176345461,3241176345489) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (8976935/67108864:ℚ) (412377202095,412377202107) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (67697191/67108864:ℚ) (10139305638574,10139305638578) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (42531367/67108864:ℚ) (4853618224172,4853618224199) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw368,pw369,pw370,pw371]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw372 := cornerPower qLo qHi (18449235/33554432:ℚ) (3875001438654,3875001438682) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (6716589/33554432:ℚ) (781166167142,781166167158) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (31882413/33554432:ℚ) (9221803835061,9221803835069) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (23493805/33554432:ℚ) (5683989955556,5683989955580) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw372,pw373,pw374,pw375]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt97 pt92 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw376 := cornerPower qLo qHi (699425/1048576:ℚ) (5263449460245,5263449460271) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (349151/1048576:ℚ) (1750020401378,1750020401401) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (873439/1048576:ℚ) (7485240393403,7485240393421) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw376,pw377,pw378,pw378]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt98 pt94 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw379 := cornerPower qLo qHi (17659539/33554432:ℚ) (3615423400072,3615423400100) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (7506285/33554432:ℚ) (931664424670,931664424688) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (15894893/33554432:ℚ) (3059791965056,3059791965084) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (41060717/33554432:ℚ) (13770958897278,13770958897311) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw213,pw24,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (343543/524288:ℚ) (5117037675488,5117037675514) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (180745/524288:ℚ) (1849051882313,1849051882337) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (311817/524288:ℚ) (4388552603448,4388552603475) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (573961/524288:ℚ) (11542736573375,11542736573389) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw213,pw13,![pw383,pw384,pw385,pw386]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt94 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def pw387 := cornerPower qLo qHi (25919117/33554432:ℚ) (6641690701212,6641690701234) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (16023923/33554432:ℚ) (3099253387918,3099253387946) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (41189747/33554432:ℚ) (13839609783054,13839609783087) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw387,pw388,pw388,pw389]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt79 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw390 := cornerPower qLo qHi (26313965/33554432:ℚ) (6802767908701,6802767908721) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (15629075/33554432:ℚ) (2979086448600,2979086448627) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (24017683/33554432:ℚ) (5886181837304,5886181837328) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (32406291/33554432:ℚ) (9463122737521,9463122737528) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw213,pw3,![pw390,pw391,pw392,pw393]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt99 pt101 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw394 := cornerPower qLo qHi (15123165/16777216:ℚ) (8483094788892,8483094788905) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (10042659/16777216:ℚ) (4433610510110,4433610510137) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (18431267/16777216:ℚ) (11607064840247,11607064840261) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw394,pw395,pw395,pw396]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt103 pt102 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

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

private def pw397 := cornerPower qLo qHi (41620531/67108864:ℚ) (4689907004200,4689907004226) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (17099725/67108864:ℚ) (1145154041719,1145154041739) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (75819981/67108864:ℚ) (12134140241251,12134140241270) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (33876941/67108864:ℚ) (3384255543062,3384255543090) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw22,pw213,![pw397,pw398,pw399,pw400]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt57 pt97 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw401 := cornerPower qLo qHi (177941/262144:ℚ) (5411380048946,5411380048971) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (84203/262144:ℚ) (1653015436416,1653015436439) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (280811/262144:ℚ) (11151915689982,11151915689993) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (149739/262144:ℚ) (4116510289758,4116510289786) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw13,pw213,![pw401,pw402,pw403,pw404]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt105 pt98 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw405 := cornerPower qLo qHi (50274957/67108864:ℚ) (6327046686047,6327046686070) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (25222515/67108864:ℚ) (2120334657618,2120334657643) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (83942771/67108864:ℚ) (14258169274256,14258169274293) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw405,pw406,pw407,pw406]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt105 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw408 := cornerPower qLo qHi (27103661/33554432:ℚ) (7129173929047,7129173929067) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (14839379/33554432:ℚ) (2744060209081,2744060209108) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (40005203/33554432:ℚ) (13214117874872,13214117874900) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw408,pw409,pw410,pw409]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt107 pt106 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw411 := cornerPower qLo qHi (40830835/67108864:ℚ) (4549653949327,4549653949354) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (17889421/67108864:ℚ) (1230100291201,1230100291221) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (59832461/67108864:ℚ) (8336824919030,8336824919043) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (51443853/67108864:ℚ) (6561781839329,6561781839351) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw187,pw3,![pw411,pw412,pw413,pw414]⟩

private def pw415 := cornerPower qLo qHi (49485261/67108864:ℚ) (6170254626616,6170254626639) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (26012211/67108864:ℚ) (2226513247746,2226513247772) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (67955251/67108864:ℚ) (10200633939717,10200633939722) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (42789427/67108864:ℚ) (4900377237968,4900377237994) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw187,pw213,![pw415,pw416,pw417,pw418]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt106 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw419 := cornerPower qLo qHi (26708813/33554432:ℚ) (6965265235254,6965265235274) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (15234227/33554432:ℚ) (2860682447230,2860682447258) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (32011443/33554432:ℚ) (9281026488756,9281026488764) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (23622835/33554432:ℚ) (5733547087496,5733547087520) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw213,![pw419,pw420,pw421,pw422]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt110 pt99 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw423 := cornerPower qLo qHi (58139687/67108864:ℚ) (7966094019161,7966094019176) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (34135001/67108864:ℚ) (3425206510039,3425206510067) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (76078041/67108864:ℚ) (12199663718831,12199663718851) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw187,pw0,![pw423,pw424,pw425,pw424]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt108 pt110 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw426 := cornerPower qLo qHi (15518013/16777216:ℚ) (8836809078642,8836809078652) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (9647811/16777216:ℚ) (4160519896153,4160519896180) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (18036419/16777216:ℚ) (11215432780825,11215432780837) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw426,pw427,pw428,pw427]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt112 pt111 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half false false

private def box_111100 : RayRectangle := box_11110.half true false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw429 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (49090413/67108864:ℚ) (6092404321945,6092404321968) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (26407059/67108864:ℚ) (2280317524326,2280317524352) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (59961491/67108864:ℚ) (8365338204572,8365338204585) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (51572883/67108864:ℚ) (6587886398023,6587886398044) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw3,pw429,![pw430,pw431,pw432,pw433]⟩

private def pw434 := cornerPower qLo qHi (56955143/67108864:ℚ) (7710388669521,7710388669537) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (35319545/67108864:ℚ) (3615499168340,3615499168367) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (52096761/67108864:ℚ) (6694266507003,6694266507024) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (60485369/67108864:ℚ) (8481474313586,8481474313598) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw213,pw429,![pw434,pw435,pw436,pw437]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt114 pt103 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw438 := cornerPower qLo qHi (15320589/16777216:ℚ) (8659285354851,8659285354862) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (9845235/16777216:ℚ) (4296264328968,4296264328995) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (14039539/16777216:ℚ) (7540083053242,7540083053259) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw213,pw213,![pw438,pw439,pw440,pw440]⟩

private def pw441 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap26Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw441.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw441 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt111 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half true true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw442 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (57744839/67108864:ℚ) (7880516963410,7880516963425) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (34529849/67108864:ℚ) (3488215173519,3488215173547) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (68084281/67108864:ℚ) (10231349248469,10231349248474) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (42918457/67108864:ℚ) (4923818740051,4923818740078) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw3,pw442,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower qLo qHi (65609569/67108864:ℚ) (9648220818405,9648220818410) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (43442335/67108864:ℚ) (5019417495500,5019417495526) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (60219551/67108864:ℚ) (8422472486471,8422472486484) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (51830943/67108864:ℚ) (6640210173051,6640210173072) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw213,pw442,![pw447,pw448,pw449,pw450]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw229.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw229 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt117 pt116 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw451 := cornerPower qLo qHi (34968391/33554432:ℚ) (10676075937434,10676075937442) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (23751865/33554432:ℚ) (5783262814037,5783262814061) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (32140473/33554432:ℚ) (9340388944736,9340388944743) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw213,pw0,![pw451,pw452,pw453,pw452]⟩

private def pw454 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw454.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw454 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt113 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 true check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half false true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw455 := cornerPower qLo qHi (34573543/33554432:ℚ) (10485641266799,10485641266805) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (24146713/33554432:ℚ) (5936380669986,5936380670010) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (32535321/33554432:ℚ) (9522911562888,9522911562894) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw0,pw213,![pw455,pw456,pw456,pw457]⟩

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_leaf box_111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt116 pt104 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half true true

private def pw458 := cornerPower qLo qHi (9725189/8388608:ℚ) (12640594794602,12640594794625) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (7052027/8388608:ℚ) (7595073331076,7595073331093) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw458,pw459,pw459,pw459]⟩

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_leaf box_111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 false check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)], ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)], ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)], ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)], ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)], ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)], ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)], ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)], ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)], ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]]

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

end HlawkaBroadInteriorFirstChart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
      let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)], ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)], ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)], ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)], ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)], ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)], ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)], ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)], ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)], ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaBroadInteriorFirstChart0.center x y, ?_⟩
  intro j
  have H := HlawkaBroadInteriorFirstChart0.verified x y hx hy j
  fin_cases j <;> exact H

#print axioms solution
