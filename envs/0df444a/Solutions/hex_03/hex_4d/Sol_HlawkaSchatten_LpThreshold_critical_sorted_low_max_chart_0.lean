-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_low_max_chart_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:38:41.13147+00:00
-- url     : https://prove2.me/submissions/149fa746-43c3-42ff-b110-d12ae95a52d4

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

namespace HlawkaSeamLowBoxChart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(15991/262144:ℚ), (-493215/1048576:ℚ), (1956689/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)] ![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)],
  cornerProfileOf 0 ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)] ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)],
  cornerProfileOf 0 ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)] ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)],
  cornerProfileOf 0 ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)] ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)],
  cornerProfileOf 0 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)],
  cornerProfileOf 0 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (4466331/8388608:ℚ) (3682425406983,3682425407011) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (12310885/8388608:ℚ) (18367656999166,18367656999244) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (6695047/16777216:ℚ) (2331596687718,2331596687743) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (18470777/16777216:ℚ) (11646525593116,11646525593131) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (15083655/16777216:ℚ) (8447994915515,8447994915528) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1382749/8388608:ℚ) (574194571882,574194571897) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (11200163/8388608:ℚ) (15811292921520,15811292921571) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (5577053/8388608:ℚ) (5236121546341,5236121546367) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (527883/16777216:ℚ) (41600400563,41600400567) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (16249333/16777216:ℚ) (9505912549426,9505912549432) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (8916491/16777216:ℚ) (3671865043793,3671865043821) (by decide +kernel)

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

private def pw15 := cornerPower qLo qHi (11152479/33554432:ℚ) (1744970350476,1744970350499) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (30790561/33554432:ℚ) (8726291583030,8726291583041) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (36318303/33554432:ℚ) (11336633997083,11336633997095) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw15,pw16,pw17,pw15]⟩

private def pw18 := cornerPower qLo qHi (1181849/33554432:ℚ) (49745256291,49745256296) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (26347673/33554432:ℚ) (6816584916242,6816584916263) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (23983975/33554432:ℚ) (5873093749529,5873093749553) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (15595367/33554432:ℚ) (2968909263289,2968909263316) (by decide +kernel)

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

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private def pw24 := cornerPower qLo qHi (20067343/67108864:ℚ) (1475774457284,1475774457306) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (55430129/67108864:ℚ) (7385743602390,7385743602408) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (78787599/67108864:ℚ) (12895464290698,12895464290723) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (4985315/33554432:ℚ) (487035089189,487035089202) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (28569117/33554432:ℚ) (7749710821202,7749710821219) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (30151139/33554432:ℚ) (8440818545449,8440818545461) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (13373923/33554432:ℚ) (2327135276898,2327135276924) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw27,pw13,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (7733015/67108864:ℚ) (325553223963,325553223974) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (50987241/67108864:ℚ) (6469710532918,6469710532940) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (66453271/67108864:ℚ) (9845606487302,9845606487306) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (24510231/67108864:ℚ) (2026216828275,2026216828299) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw27,pw22,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw36.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw38 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001100 : CornerCheck form profiles criticalQ box_0001100 :=
  cornerCheck_leaf box_0001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0001101 : RayRectangle := box_000110.half true true

private def pw39 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (557179/2097152:ℚ) (1223601054059,1223601054079) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1539973/2097152:ℚ) (6129568424353,6129568424376) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (2654331/2097152:ℚ) (14527188030331,14527188030370) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (686925/8388608:ℚ) (189449532351,189449532359) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (5604531/8388608:ℚ) (5277069671464,5277069671490) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (9075533/8388608:ℚ) (11328634588464,11328634588476) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (2784077/8388608:ℚ) (1740961791770,1740961791794) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw27,pw39,![pw43,pw44,pw45,pw46]⟩

private def gap4Cap : ℚ := pw37.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001101 : CornerCheck form profiles criticalQ box_0001101 :=
  cornerCheck_leaf box_0001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_000110 : CornerCheck form profiles criticalQ box_000110 :=
  cornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def pw47 := cornerPower qLo qHi (427433/4194304:ℚ) (267945890185,267945890194) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2524585/4194304:ℚ) (4472635069030,4472635069057) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (3766871/4194304:ℚ) (8433644426498,8433644426511) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1669719/4194304:ℚ) (2322677020537,2322677020563) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw39,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := pw22.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_000111 : CornerCheck form profiles criticalQ box_000111 :=
  cornerCheck_leaf box_000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def pw51 := cornerPower qLo qHi (79521/4194304:ℚ) (18638559164,18638559168) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (5322401/4194304:ℚ) (14586822738177,14586822738217) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3066207/4194304:ℚ) (6086287795086,6086287795109) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw51,pw52,pw51,pw53]⟩

private def pw54 := cornerPower qLo qHi (2555699/16777216:ℚ) (506701848961,506701848974) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (15138611/16777216:ℚ) (8496831297042,8496831297054) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (5832909/16777216:ℚ) (1873976819460,1873976819484) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (10027213/16777216:ℚ) (4422807410221,4422807410249) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw54,pw55,pw56,pw57]⟩

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half false true

private def pw58 := cornerPower qLo qHi (1700833/8388608:ℚ) (797216444914,797216444930) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (10089441/8388608:ℚ) (13399168944508,13399168944537) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (6687775/8388608:ℚ) (6982752019779,6982752019799) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw39,pw0,![pw58,pw59,pw58,pw60]⟩

private def pw61 := cornerPower qLo qHi (5639281/16777216:ℚ) (1776341006992,1776341007015) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (14027889/16777216:ℚ) (7530168736938,7530168736956) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2749327/16777216:ℚ) (568882088213,568882088227) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (11137935/16777216:ℚ) (5224094843260,5224094843285) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw39,pw3,![pw61,pw62,pw63,pw64]⟩

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw65 := cornerPower qLo qHi (7349013/33554432:ℚ) (900915674741,900915674759) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (24126229/33554432:ℚ) (5928400912382,5928400912406) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (17816811/33554432:ℚ) (3666589060720,3666589060747) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw65,pw66,pw67,pw67]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw68 := cornerPower qLo qHi (4601313/67108864:ℚ) (142976657574,142976657581) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (46544353/67108864:ℚ) (5599239304842,5599239304867) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (54118943/67108864:ℚ) (7110760183410,7110760183429) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (28953119/67108864:ℚ) (2638485472536,2638485472562) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (16935641/67108864:ℚ) (1127786522318,1127786522338) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (42101465/67108864:ℚ) (4776090490986,4776090491013) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (41784615/67108864:ℚ) (4719245784352,4719245784379) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33396007/67108864:ℚ) (3308423488453,3308423488480) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw72,pw73,pw74,pw75]⟩

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw76 := cornerPower qLo qHi (2396657/8388608:ℚ) (1372926339279,1372926339301) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (4493809/8388608:ℚ) (3718397629930,3718397629958) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (5991951/8388608:ℚ) (5866818717043,5866818717067) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (3894799/8388608:ℚ) (2964031446954,2964031446981) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw39,![pw76,pw77,pw78,pw79]⟩

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt11 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw80 := cornerPower qLo qHi (13516177/33554432:ℚ) (2366489679071,2366489679097) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (21904785/33554432:ℚ) (5086835270880,5086835270906) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (11649647/33554432:ℚ) (1869861261338,1869861261362) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (20038255/33554432:ℚ) (4417156203268,4417156203295) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw39,pw13,![pw80,pw81,pw82,pw83]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt16 pt15 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw84 := cornerPower qLo qHi (10432595/33554432:ℚ) (1569846970161,1569846970184) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (23015507/33554432:ℚ) (5501677477601,5501677477626) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (14733229/33554432:ℚ) (2713014154612,2713014154639) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (18927533/33554432:ℚ) (4035429414972,4035429415000) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (23102805/67108864:ℚ) (1844929666602,1844929666626) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (39880021/67108864:ℚ) (4382880493903,4382880493930) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (35617451/67108864:ℚ) (3663952119274,3663952119302) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw88,pw89,pw90,pw90]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def box_001111010 : RayRectangle := box_00111101.half true false

private def pw91 := cornerPower qLo qHi (36108897/134217728:ℚ) (1248134132949,1248134132969) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (78051937/134217728:ℚ) (4235047689354,4235047689382) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (89720223/134217728:ℚ) (5281521970173,5281521970199) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (64554399/134217728:ℚ) (3134481535690,3134481535718) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (48443225/134217728:ℚ) (1988530755448,1988530755473) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (73609049/134217728:ℚ) (3859375905621,3859375905649) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (77385895/134217728:ℚ) (4177911843873,4177911843900) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (68997287/134217728:ℚ) (3483220076804,3483220076832) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw100.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw100 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111010 : CornerCheck form profiles criticalQ box_001111010 :=
  cornerCheck_leaf box_001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_001111011 : RayRectangle := box_00111101.half true true

private def pw101 := cornerPower qLo qHi (6335105/16777216:ℚ) (2136065798835,2136065798860) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (8432257/16777216:ℚ) (3360865608759,3360865608787) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (10442111/16777216:ℚ) (4716351355386,4716351355412) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8344959/16777216:ℚ) (3305884732789,3305884732817) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw39,![pw101,pw102,pw103,pw104]⟩

private def gap8Cap : ℚ := pw99.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111011 : CornerCheck form profiles criticalQ box_001111011 :=
  cornerCheck_leaf box_001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt19 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_split box_00111101 true check_001111010 check_001111011

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw105 := cornerPower qLo qHi (29269969/67108864:ℚ) (2684396586258,2684396586285) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (37658577/67108864:ℚ) (4002281006257,4002281006284) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (29450287/67108864:ℚ) (2710654707357,2710654707384) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (37838895/67108864:ℚ) (4032697498934,4032697498962) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw39,pw22,![pw105,pw106,pw107,pw108]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt20 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw109 := cornerPower qLo qHi (26186387/67108864:ℚ) (2250189024738,2250189024764) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (38769299/67108864:ℚ) (4190986026061,4190986026088) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32533869/67108864:ℚ) (3174079324830,3174079324857) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (36728173/67108864:ℚ) (3846693875847,3846693875875) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw37,pw22,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (54610389/134217728:ℚ) (2404458487387,2404458487413) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (71387605/134217728:ℚ) (3676408608213,3676408608240) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (71218731/134217728:ℚ) (3662633911132,3662633911160) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw113,pw114,pw115,pw115]⟩

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt24 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def box_00111111010 : RayRectangle := box_0011111101.half true false

private def pw116 := cornerPower qLo qHi (99124065/268435456:ℚ) (2061811209506,2061811209531) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (141067105/268435456:ℚ) (3606941427979,3606941428007) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (160922783/268435456:ℚ) (4444121440868,4444121440896) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (135756959/268435456:ℚ) (3394124943155,3394124943183) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw22,pw99,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (111458393/268435456:ℚ) (2483000795438,2483000795464) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (136624217/268435456:ℚ) (3428555418753,3428555418781) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (148588455/268435456:ℚ) (3916469560652,3916469560679) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (140199847/268435456:ℚ) (3571858296132,3571858296160) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw37,pw99,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw125 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap9Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw125.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw125 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111010 : CornerCheck form profiles criticalQ box_00111111010 :=
  cornerCheck_leaf box_00111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt29 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_00111111011 : RayRectangle := box_0011111101.half true true

private def pw126 := cornerPower qLo qHi (14212001/33554432:ℚ) (2562470953162,2562470953189) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (16309153/33554432:ℚ) (3187145945260,3187145945287) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (19342431/33554432:ℚ) (4176528192158,4176528192185) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (17245279/33554432:ℚ) (3481926253419,3481926253447) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw37,pw39,![pw126,pw127,pw128,pw129]⟩

private def gap10Cap : ℚ := pw124.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111011 : CornerCheck form profiles criticalQ box_00111111011 :=
  cornerCheck_leaf box_00111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt25 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_split box_0011111101 true check_00111111010 check_00111111011

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def box_00111111100 : RayRectangle := box_0011111110.half false false

private def pw130 := cornerPower qLo qHi (13864089/33554432:ℚ) (2463761057394,2463761057420) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (19106969/33554432:ℚ) (4096232452535,4096232452563) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (15496039/33554432:ℚ) (2938994779074,2938994779101) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (18641767/33554432:ℚ) (3939290499590,3939290499617) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw99,pw22,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (57693971/134217728:ℚ) (2623172316250,2623172316277) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (70276883/134217728:ℚ) (3586160072291,3586160072319) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (68135149/134217728:ℚ) (3414489209716,3414489209743) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (72329453/134217728:ℚ) (3753582497149,3753582497176) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw99,pw37,![pw134,pw135,pw136,pw137]⟩

private theorem check_00111111100 : CornerCheck form profiles criticalQ box_00111111100 :=
  cornerCheck_leaf box_00111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt28 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00111111101 : RayRectangle := box_0011111110.half false true

private def pw138 := cornerPower qLo qHi (60777553/134217728:ℚ) (2848834543942,2848834543969) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (69166161/134217728:ℚ) (3496742090160,3496742090188) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (65051567/134217728:ℚ) (3172829133839,3172829133867) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (73440175/134217728:ℚ) (3845351771730,3845351771758) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw39,pw37,![pw138,pw139,pw140,pw141]⟩

private theorem check_00111111101 : CornerCheck form profiles criticalQ box_00111111101 :=
  cornerCheck_leaf box_00111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt33 pt26 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_split box_0011111110 false check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def box_001111111100 : RayRectangle := box_00111111110.half true false

private def pw142 := cornerPower qLo qHi (117625557/268435456:ℚ) (2704253579486,2704253579513) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (134402773/268435456:ℚ) (3340620190646,3340620190673) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (142421291/268435456:ℚ) (3661974872713,3661974872741) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw99,pw99,![pw142,pw143,pw144,pw144]⟩

private theorem check_001111111100 : CornerCheck form profiles criticalQ box_001111111100 :=
  cornerCheck_leaf box_001111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt30 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111101 : RayRectangle := box_00111111110.half true true

private def pw145 := cornerPower qLo qHi (29965793/67108864:ℚ) (2786242181489,2786242181516) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32062945/67108864:ℚ) (3101568037510,3101568037537) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (37143071/67108864:ℚ) (3915794019620,3915794019648) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (35045919/67108864:ℚ) (3571205334146,3571205334174) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw99,pw39,![pw145,pw146,pw147,pw148]⟩

private theorem check_001111111101 : CornerCheck form profiles criticalQ box_001111111101 :=
  cornerCheck_leaf box_001111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_split box_00111111110 true check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def box_0011111111100 : RayRectangle := box_001111111110.half false false

private def pw149 := cornerPower qLo qHi (29617881/67108864:ℚ) (2735144426976,2735144427003) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (34860761/67108864:ℚ) (3541346920527,3541346920555) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (33296679/67108864:ℚ) (3292840917378,3292840917405) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (36442407/67108864:ℚ) (3799364874409,3799364874437) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw124,pw37,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (120709139/268435456:ℚ) (2817474211549,2817474211576) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (133292051/268435456:ℚ) (3296969509389,3296969509416) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (139337709/268435456:ℚ) (3537107882267,3537107882294) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (143532013/268435456:ℚ) (3707343250297,3707343250325) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw124,pw99,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw158 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap11Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw158.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw158 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111100 : CornerCheck form profiles criticalQ box_0011111111100 :=
  cornerCheck_leaf box_0011111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0011111111101 : RayRectangle := box_001111111110.half false true

private def pw159 := cornerPower qLo qHi (123792721/268435456:ℚ) (2932399557659,2932399557686) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (132181329/268435456:ℚ) (3253531086915,3253531086943) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (136254127/268435456:ℚ) (3413847017062,3413847017089) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (144642735/268435456:ℚ) (3752917465280,3752917465307) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw39,pw99,![pw159,pw160,pw161,pw162]⟩

private def gap12Cap : ℚ := pw157.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw157 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111101 : CornerCheck form profiles criticalQ box_0011111111101 :=
  cornerCheck_leaf box_0011111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt38 pt34 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_split box_001111111110 false check_0011111111100 check_0011111111101

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def box_00111111111100 : RayRectangle := box_0011111111110.half true false

private def pw163 := cornerPower qLo qHi (237488729/536870912:ℚ) (2745134909396,2745134909423) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (262654553/536870912:ℚ) (3220275381086,3220275381114) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (290993575/536870912:ℚ) (3788099804081,3788099804109) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (282604967/536870912:ℚ) (3616485000173,3616485000201) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw99,pw124,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (243655893/536870912:ℚ) (2858976151018,2858976151045) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (260433109/536870912:ℚ) (3177214240722,3177214240750) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (284826411/536870912:ℚ) (3661645369918,3661645369945) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw124,pw124,![pw167,pw168,pw169,pw169]⟩

private theorem check_00111111111100 : CornerCheck form profiles criticalQ box_00111111111100 :=
  cornerCheck_leaf box_00111111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_00111111111101 : RayRectangle := box_0011111111110.half true true

private def pw170 := cornerPower qLo qHi (61473377/134217728:ℚ) (2900701641290,2900701641317) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (63570529/134217728:ℚ) (3059102221337,3059102221364) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (72744351/134217728:ℚ) (3787766157390,3787766157418) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (70647199/134217728:ℚ) (3616157014044,3616157014072) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw124,pw39,![pw170,pw171,pw172,pw173]⟩

private theorem check_00111111111101 : CornerCheck form profiles criticalQ box_00111111111101 :=
  cornerCheck_leaf box_00111111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt36 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_split box_0011111111110 true check_00111111111100 check_00111111111101

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def box_00111111111110 : RayRectangle := box_0011111111111.half true false

private def box_001111111111100 : RayRectangle := box_00111111111110.half false false

private def pw174 := cornerPower qLo qHi (61125465/134217728:ℚ) (2874724919989,2874724920016) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (66368345/134217728:ℚ) (3275223719855,3275223719882) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (68897959/134217728:ℚ) (3475275758319,3475275758347) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (72043687/134217728:ℚ) (3730104669376,3730104669404) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw157,pw99,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (246739475/536870912:ℚ) (2916534706177,2916534706204) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (259322387/536870912:ℚ) (3155763995028,3155763995056) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (281742829/536870912:ℚ) (3599014118874,3599014118901) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (285937133/536870912:ℚ) (3684303036643,3684303036671) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw157,pw124,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw183 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw183.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw183 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111100 : CornerCheck form profiles criticalQ box_001111111111100 :=
  cornerCheck_leaf box_001111111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_001111111111101 : RayRectangle := box_00111111111110.half false true

private def pw184 := cornerPower qLo qHi (249823057/536870912:ℚ) (2974515590641,2974515590668) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (258211665/536870912:ℚ) (3134367425644,3134367425672) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (278659247/536870912:ℚ) (3536782571721,3536782571749) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (287047855/536870912:ℚ) (3707012246680,3707012246708) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw39,pw124,![pw184,pw185,pw186,pw187]⟩

private def gap14Cap : ℚ := pw182.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111101 : CornerCheck form profiles criticalQ box_001111111111101 :=
  cornerCheck_leaf box_001111111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt39 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_00111111111110 : CornerCheck form profiles criticalQ box_00111111111110 :=
  cornerCheck_split box_00111111111110 false check_001111111111100 check_001111111111101

private def box_00111111111111 : RayRectangle := box_0011111111111.half true true

private def box_001111111111110 : RayRectangle := box_00111111111111.half false false

private def pw188 := cornerPower qLo qHi (124488545/268435456:ℚ) (2958566879353,2958566879380) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (126585697/268435456:ℚ) (3037950437383,3037950437411) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (143946911/268435456:ℚ) (3724342949216,3724342949243) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (141849759/268435456:ℚ) (3638710590229,3638710590257) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw157,pw39,![pw188,pw189,pw190,pw191]⟩

private theorem check_001111111111110 : CornerCheck form profiles criticalQ box_001111111111110 :=
  cornerCheck_leaf box_001111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_001111111111111 : RayRectangle := box_00111111111111.half false true

private def box_0011111111111110 : RayRectangle := box_001111111111111.half true false

private def pw192 := cornerPower qLo qHi (495716565/1073741824:ℚ) (2937523046623,2937523046650) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (512493781/1073741824:ℚ) (3096650428111,3096650428138) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (569636651/1073741824:ℚ) (3661480622624,3661480622651) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw192,pw193,pw194,pw194]⟩

private def pw195 := cornerPower qLo qHi (501883729/1073741824:ℚ) (2995656624795,2995656624823) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (510272337/1073741824:ℚ) (3075402985154,3075402985182) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (563469487/1073741824:ℚ) (3598850417280,3598850417308) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (571858095/1073741824:ℚ) (3684137913835,3684137913863) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw39,pw157,![pw195,pw196,pw197,pw198]⟩

private theorem check_0011111111111110 : CornerCheck form profiles criticalQ box_0011111111111110 :=
  cornerCheck_leaf box_0011111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_0011111111111111 : RayRectangle := box_001111111111111.half true true

private def pw199 := cornerPower qLo qHi (246153/524288:ℚ) (3016852867198,3016852867225) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (278135/524288:ℚ) (3661315878065,3661315878093) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw39,pw39,![pw199,pw199,pw200,pw200]⟩

private theorem check_0011111111111111 : CornerCheck form profiles criticalQ box_0011111111111111 :=
  cornerCheck_leaf box_0011111111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt46 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_001111111111111 : CornerCheck form profiles criticalQ box_001111111111111 :=
  cornerCheck_split box_001111111111111 true check_0011111111111110 check_0011111111111111

private theorem check_00111111111111 : CornerCheck form profiles criticalQ box_00111111111111 :=
  cornerCheck_split box_00111111111111 false check_001111111111110 check_001111111111111

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_split box_0011111111111 true check_00111111111110 check_00111111111111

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

private def box_01000 : RayRectangle := box_0100.half false false

private def pw201 := cornerPower qLo qHi (25333/65536:ℚ) (2216859080239,2216859080264) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (74485/65536:ℚ) (12249160027164,12249160027184) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (56587/65536:ℚ) (7923875133061,7923875133077) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw201,pw202,pw201,pw203]⟩

private def pw204 := cornerPower qLo qHi (8722863/16777216:ℚ) (3546289725130,3546289725158) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (12917167/16777216:ℚ) (6607289759694,6607289759715) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (334255/16777216:ℚ) (20162585822,20162585826) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (12248657/16777216:ℚ) (6073573878723,6073573878747) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw204,pw205,pw206,pw207]⟩

private def gap15Cap : ℚ := pw22.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_leaf box_01000 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt15 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_01001 : RayRectangle := box_0100.half false true

private def pw208 := cornerPower qLo qHi (4784415/8388608:ℚ) (4106665874354,4106665874381) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (8978719/8388608:ℚ) (11137691728339,11137691728350) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (7798497/8388608:ℚ) (8908200585127,8908200585137) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw208,pw209,pw208,pw210]⟩

private def pw211 := cornerPower qLo qHi (11806445/16777216:ℚ) (5729721821287,5729721821311) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3417837/16777216:ℚ) (803231553624,803231553640) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (13359379/16777216:ℚ) (6969376298350,6969376298370) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw211,pw211,pw212,pw213]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw23.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 false check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw214 := cornerPower qLo qHi (19683341/33554432:ℚ) (4293799217719,4293799217747) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5482483/33554432:ℚ) (566232686209,566232686223) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (22259699/33554432:ℚ) (5218085320056,5218085320081) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw214,pw214,pw215,pw216]⟩

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt20 pt51 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw217 := cornerPower qLo qHi (16599759/33554432:ℚ) (3277624590410,3277624590438) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (20794063/33554432:ℚ) (4684120867203,4684120867230) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8566065/33554432:ℚ) (1148595530736,1148595530756) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (21148977/33554432:ℚ) (4811467784696,4811467784723) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (35437133/67108864:ℚ) (3634595838793,3634595838821) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (23283123/67108864:ℚ) (1867804734825,1867804734849) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (40060339/67108864:ℚ) (4414331599909,4414331599936) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw221,pw221,pw222,pw223]⟩

private def gap17Cap : ℚ := pw37.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt26 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def box_01010101000 : RayRectangle := box_0101010100.half false false

private def pw224 := cornerPower qLo qHi (1925735/4194304:ℚ) (2911938633929,2911938633956) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2318951/4194304:ℚ) (3909136576014,3909136576042) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1744281/4194304:ℚ) (2489203560714,2489203560740) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (2399641/4194304:ℚ) (4126909915866,4126909915893) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw99,pw22,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower qLo qHi (63861135/134217728:ℚ) (3081296531476,3081296531503) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (68055439/134217728:ℚ) (3408160171995,3408160172023) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (61967985/134217728:ℚ) (2937779598411,2937779598439) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (74550897/134217728:ℚ) (3937936560079,3937936560107) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw99,pw37,![pw228,pw229,pw230,pw231]⟩

private def gap18Cap : ℚ := pw124.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101000 : CornerCheck form profiles criticalQ box_01010101000 :=
  cornerCheck_leaf box_01010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt34 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_01010101001 : RayRectangle := box_0101010100.half false true

private def pw232 := cornerPower qLo qHi (32353551/67108864:ℚ) (3146241518975,3146241519002) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (36547855/67108864:ℚ) (3816804153703,3816804153730) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (26366705/67108864:ℚ) (2274796919314,2274796919340) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (38949617/67108864:ℚ) (4221922894293,4221922894321) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw37,pw22,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (66944717/134217728:ℚ) (3320419954641,3320419954668) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (58884403/134217728:ℚ) (2709475267869,2709475267896) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (75661619/134217728:ℚ) (4031331796985,4031331797012) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw236,pw236,pw237,pw238]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw125.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw125 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101001 : CornerCheck form profiles criticalQ box_01010101001 :=
  cornerCheck_leaf box_01010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_split box_0101010100 false check_01010101000 check_01010101001

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def box_0101010101000 : RayRectangle := box_010101010100.half false false

private def pw239 := cornerPower qLo qHi (3894959/8388608:ℚ) (2964224440128,2964224440156) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4288175/8388608:ℚ) (3452346273806,3452346273833) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3969361/8388608:ℚ) (3054469849019,3054469849046) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (4624721/8388608:ℚ) (3891542545781,3891542545809) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw124,pw37,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (126876303/268435456:ℚ) (3049011861259,3049011861286) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (131070607/268435456:ℚ) (3210305661694,3210305661721) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (133170545/268435456:ℚ) (3292207266144,3292207266172) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (145753457/268435456:ℚ) (3798696860147,3798696860175) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw124,pw99,![pw243,pw244,pw245,pw246]⟩

private def gap20Cap : ℚ := pw157.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw157 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101000 : CornerCheck form profiles criticalQ box_0101010101000 :=
  cornerCheck_leaf box_0101010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt39 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0101010101001 : RayRectangle := box_010101010100.half false true

private def pw247 := cornerPower qLo qHi (129959885/268435456:ℚ) (3167293981024,3167293981052) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (130086963/268435456:ℚ) (3172204106511,3172204106539) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (146864179/268435456:ℚ) (3844680784493,3844680784521) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw99,pw99,![pw247,pw247,pw248,pw249]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw158.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw158 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101001 : CornerCheck form profiles criticalQ box_0101010101001 :=
  cornerCheck_leaf box_0101010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt62 pt58 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_split box_010101010100 false check_0101010101000 check_0101010101001

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def box_01010101010100 : RayRectangle := box_0101010101010.half true false

private def box_010101010101000 : RayRectangle := box_01010101010100.half false false

private def box_0101010101010000 : RayRectangle := box_010101010101000.half true false

private def pw250 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (497408499/1073741824:ℚ) (2953429867218,2953429867245) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (522574323/1073741824:ℚ) (3193744133252,3193744133279) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (551167501/1073741824:ℚ) (3475114156938,3475114156966) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (576333325/1073741824:ℚ) (3729938791905,3729938791933) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw39,pw250,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (7833407/16777216:ℚ) (2990495925094,2990495925121) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (8226623/16777216:ℚ) (3231891703151,3231891703178) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (8419521/16777216:ℚ) (3352823546756,3352823546783) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (9074881/16777216:ℚ) (3775781556043,3775781556071) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw157,pw99,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (503575663/1073741824:ℚ) (3011678713427,3011678713454) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (520352879/1073741824:ℚ) (3172252679683,3172252679710) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (545000337/1073741824:ℚ) (3413686475864,3413686475892) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (578554769/1073741824:ℚ) (3752751214108,3752751214135) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw157,pw250,![pw259,pw260,pw261,pw262]⟩

private def gap22Cap : ℚ := pw182.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-3/128:ℚ) pw263.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-3/128:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw263 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101010000 : CornerCheck form profiles criticalQ box_0101010101010000 :=
  cornerCheck_leaf box_0101010101010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_0101010101010001 : RayRectangle := box_010101010101000.half true true

private def pw264 := cornerPower qLo qHi (252906639/536870912:ℚ) (3032916632946,3032916632973) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (257100943/536870912:ℚ) (3113024628280,3113024628307) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (275575665/536870912:ℚ) (3474952558330,3474952558358) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (288158577/536870912:ℚ) (3729772917157,3729772917184) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw157,pw124,![pw264,pw265,pw266,pw267]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (-3/128:ℚ) (-1/64:ℚ) pw158.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-3/128:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw158 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101010001 : CornerCheck form profiles criticalQ box_0101010101010001 :=
  cornerCheck_leaf box_0101010101010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt45 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_010101010101000 : CornerCheck form profiles criticalQ box_010101010101000 :=
  cornerCheck_split box_010101010101000 true check_0101010101010000 check_0101010101010001

private def box_010101010101001 : RayRectangle := box_01010101010100.half false true

private def pw268 := cornerPower qLo qHi (255990221/536870912:ℚ) (3091735699229,3091735699257) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (272492083/536870912:ℚ) (3413525937453,3413525937481) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (289269299/536870912:ℚ) (3752584965654,3752584965682) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw124,pw124,![pw268,pw268,pw269,pw270]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw183.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw183 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010101001 : CornerCheck form profiles criticalQ box_010101010101001 :=
  cornerCheck_leaf box_010101010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt62 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_01010101010100 : CornerCheck form profiles criticalQ box_01010101010100 :=
  cornerCheck_split box_01010101010100 false check_010101010101000 check_010101010101001

private def box_01010101010101 : RayRectangle := box_0101010101010.half true true

private def box_010101010101010 : RayRectangle := box_01010101010101.half false false

private def box_0101010101010100 : RayRectangle := box_010101010101010.half true false

private def box_01010101010101000 : RayRectangle := box_0101010101010100.half false false

private def pw271 := cornerPower qLo qHi (15710303/33554432:ℚ) (3003663726298,3003663726325) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16103519/33554432:ℚ) (3123689299455,3123689299483) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (17319841/33554432:ℚ) (3505817257819,3505817257847) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (17975201/33554432:ℚ) (3718386154525,3718386154553) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw182,pw124,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (504967311/1073741824:ℚ) (3024880814520,3024880814547) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (509161615/1073741824:ℚ) (3064799522606,3064799522633) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (560385905/1073741824:ℚ) (3567685091649,3567685091677) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (572968817/1073741824:ℚ) (3695485893599,3695485893627) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw182,pw157,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap26Cap : ℚ := pw279.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_uniform pw279 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010101000 : CornerCheck form profiles criticalQ box_01010101010101000 :=
  cornerCheck_leaf box_01010101010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt48 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01010101010101001 : RayRectangle := box_0101010101010100.half false true

private def pw280 := cornerPower qLo qHi (508050893/1073741824:ℚ) (3054209582297,3054209582325) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (557302323/1073741824:ℚ) (3536619920589,3536619920617) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (574079539/1073741824:ℚ) (3706846748962,3706846748990) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw280,pw280,pw281,pw282]⟩

private def pw283 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (1/256:ℚ) (1/128:ℚ) pw283.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw283 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010101001 : CornerCheck form profiles criticalQ box_01010101010101001 :=
  cornerCheck_leaf box_01010101010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_0101010101010100 : CornerCheck form profiles criticalQ box_0101010101010100 :=
  cornerCheck_split box_0101010101010100 false check_01010101010101000 check_01010101010101001

private def box_0101010101010101 : RayRectangle := box_010101010101010.half true true

private def box_01010101010101010 : RayRectangle := box_0101010101010101.half false false

private def pw284 := cornerPower qLo qHi (253602463/536870912:ℚ) (3046152970817,3046152970845) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (251505311/536870912:ℚ) (3006324443189,3006324443216) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (283268449/536870912:ℚ) (3629951447342,3629951447370) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (285365601/536870912:ℚ) (3672637887649,3672637887676) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw182,pw39,![pw284,pw285,pw286,pw287]⟩

private theorem check_01010101010101010 : CornerCheck form profiles criticalQ box_01010101010101010 :=
  cornerCheck_leaf box_01010101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt49 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_01010101010101011 : RayRectangle := box_0101010101010101.half false true

private def pw288 := cornerPower qLo qHi (127572127/268435456:ℚ) (3075557460758,3075557460785) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (125474975/268435456:ℚ) (2995809609804,2995809609832) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (140863329/268435456:ℚ) (3598686718435,3598686718463) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (142960481/268435456:ℚ) (3683972793758,3683972793785) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw157,pw39,![pw288,pw289,pw290,pw291]⟩

private theorem check_01010101010101011 : CornerCheck form profiles criticalQ box_01010101010101011 :=
  cornerCheck_leaf box_01010101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt72 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_0101010101010101 : CornerCheck form profiles criticalQ box_0101010101010101 :=
  cornerCheck_split box_0101010101010101 false check_01010101010101010 check_01010101010101011

private theorem check_010101010101010 : CornerCheck form profiles criticalQ box_010101010101010 :=
  cornerCheck_split box_010101010101010 true check_0101010101010100 check_0101010101010101

private def box_010101010101011 : RayRectangle := box_01010101010101.half false true

private def box_0101010101010110 : RayRectangle := box_010101010101011.half true false

private def pw292 := cornerPower qLo qHi (514218057/1073741824:ℚ) (3113179798635,3113179798663) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (505829449/1073741824:ℚ) (3033070317484,3033070317512) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (551135159/1073741824:ℚ) (3474790962495,3474790962523) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (576300983/1073741824:ℚ) (3729607045131,3729607045158) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw124,pw157,![pw292,pw293,pw294,pw295]⟩

private theorem check_0101010101010110 : CornerCheck form profiles criticalQ box_0101010101010110 :=
  cornerCheck_leaf box_0101010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt71 pt68 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_0101010101010111 : RayRectangle := box_010101010101011.half true true

private def box_01010101010101110 : RayRectangle := box_0101010101010111.half true false

private def pw296 := cornerPower qLo qHi (1018339401/2147483648:ℚ) (3064876661659,3064876661687) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1009950793/2147483648:ℚ) (3024957581226,3024957581254) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1120755639/2147483648:ℚ) (3567603504201,3567603504229) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (1145921463/2147483648:ℚ) (3695403239453,3695403239481) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw157,pw182,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (1030673729/2147483648:ℚ) (3123922350024,3123922350052) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1005507905/2147483648:ℚ) (3003893431075,3003893431102) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1108421311/2147483648:ℚ) (3505574072718,3505574072746) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (1150364351/2147483648:ℚ) (3718137628126,3718137628154) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw124,pw182,![pw300,pw301,pw302,pw303]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (-1/128:ℚ) (-1/256:ℚ) pw283.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw283 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010101110 : CornerCheck form profiles criticalQ box_01010101010101110 :=
  cornerCheck_leaf box_01010101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt75 pt74 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_01010101010101111 : RayRectangle := box_0101010101010111.half true true

private def pw304 := cornerPower qLo qHi (64556959/134217728:ℚ) (3134678552766,3134678552793) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (62459807/134217728:ℚ) (2974820764846,2974820764873) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (69660769/134217728:ℚ) (3536457272218,3536457272245) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (71757921/134217728:ℚ) (3706681253971,3706681253999) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw124,pw39,![pw304,pw305,pw306,pw307]⟩

private def gap29Cap : ℚ := pw279.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_uniform pw279 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010101111 : CornerCheck form profiles criticalQ box_01010101010101111 :=
  cornerCheck_leaf box_01010101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt73 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_0101010101010111 : CornerCheck form profiles criticalQ box_0101010101010111 :=
  cornerCheck_split box_0101010101010111 true check_01010101010101110 check_01010101010101111

private theorem check_010101010101011 : CornerCheck form profiles criticalQ box_010101010101011 :=
  cornerCheck_split box_010101010101011 true check_0101010101010110 check_0101010101010111

private theorem check_01010101010101 : CornerCheck form profiles criticalQ box_01010101010101 :=
  cornerCheck_split box_01010101010101 false check_010101010101010 check_010101010101011

private theorem check_0101010101010 : CornerCheck form profiles criticalQ box_0101010101010 :=
  cornerCheck_split box_0101010101010 true check_01010101010100 check_01010101010101

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def box_01010101010110 : RayRectangle := box_0101010101011.half true false

private def pw308 := cornerPower qLo qHi (262157385/536870912:ℚ) (3210619549744,3210619549772) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (253768777/536870912:ℚ) (3049319834204,3049319834231) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (266324919/536870912:ℚ) (3291890457405,3291890457433) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (291490743/536870912:ℚ) (3798362869273,3798362869301) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw99,pw124,![pw308,pw309,pw310,pw311]⟩

private theorem check_01010101010110 : CornerCheck form profiles criticalQ box_01010101010110 :=
  cornerCheck_leaf box_01010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt68 pt63 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_01010101010111 : RayRectangle := box_0101010101011.half true true

private def box_010101010101110 : RayRectangle := box_01010101010111.half true false

private def pw312 := cornerPower qLo qHi (526552385/1073741824:ℚ) (3232363705388,3232363705416) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (501386561/1073741824:ℚ) (2990954596814,2990954596841) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (538800831/1073741824:ℚ) (3352345127086,3352345127114) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (580743871/1073741824:ℚ) (3775281691352,3775281691380) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw99,pw157,![pw312,pw313,pw314,pw315]⟩

private theorem check_010101010101110 : CornerCheck form profiles criticalQ box_010101010101110 :=
  cornerCheck_leaf box_010101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt74 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_010101010101111 : RayRectangle := box_01010101010111.half true true

private def box_0101010101011110 : RayRectangle := box_010101010101111.half false false

private def pw316 := cornerPower qLo qHi (520385221/1073741824:ℚ) (3172565189432,3172565189459) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (503608005/1073741824:ℚ) (3011985289268,3011985289295) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (544967995/1073741824:ℚ) (3413365401828,3413365401856) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (578522427/1073741824:ℚ) (3752418719918,3752418719946) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw250,pw157,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (130655709/268435456:ℚ) (3194214071689,3194214071716) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (124364253/268435456:ℚ) (2953886432593,2953886432620) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (137779747/268435456:ℚ) (3474629369434,3474629369462) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (144071203/268435456:ℚ) (3729441175827,3729441175855) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw250,pw39,![pw320,pw321,pw322,pw323]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (3/128:ℚ) pw158.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw158 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101011110 : CornerCheck form profiles criticalQ box_0101010101011110 :=
  cornerCheck_leaf box_0101010101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt77 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_0101010101011111 : RayRectangle := box_010101010101111.half false true

private def pw324 := cornerPower qLo qHi (33049375/67108864:ℚ) (3254161980708,3254161980736) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (30952223/67108864:ℚ) (2933006713947,2933006713974) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (34059489/67108864:ℚ) (3413204868990,3413204869018) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (36156641/67108864:ℚ) (3752252476901,3752252476929) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw99,pw39,![pw324,pw325,pw326,pw327]⟩

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/128:ℚ) (1/32:ℚ) pw263.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw263 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101011111 : CornerCheck form profiles criticalQ box_0101010101011111 :=
  cornerCheck_leaf box_0101010101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt81 pt79 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_010101010101111 : CornerCheck form profiles criticalQ box_010101010101111 :=
  cornerCheck_split box_010101010101111 false check_0101010101011110 check_0101010101011111

private theorem check_01010101010111 : CornerCheck form profiles criticalQ box_01010101010111 :=
  cornerCheck_split box_01010101010111 true check_010101010101110 check_010101010101111

private theorem check_0101010101011 : CornerCheck form profiles criticalQ box_0101010101011 :=
  cornerCheck_split box_0101010101011 true check_01010101010110 check_01010101010111

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw328 := cornerPower qLo qHi (136127049/268435456:ℚ) (3408801969643,3408801969670) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (127738441/268435456:ℚ) (3081914887814,3081914887842) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (123919799/268435456:ℚ) (2937172077635,2937172077663) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (149085623/268435456:ℚ) (3937259654742,3937259654770) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw37,pw99,![pw328,pw329,pw330,pw331]⟩

private theorem check_010101010110 : CornerCheck form profiles criticalQ box_010101010110 :=
  cornerCheck_leaf box_010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt63 pt60 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def box_0101010101110 : RayRectangle := box_010101010111.half true false

private def pw332 := cornerPower qLo qHi (274491713/536870912:ℚ) (3453313574391,3453313574419) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (249325889/536870912:ℚ) (2965138827168,2965138827195) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (253990591/536870912:ℚ) (3053545388997,3053545389024) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (295933631/536870912:ℚ) (3890531635592,3890531635620) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw37,pw124,![pw332,pw333,pw334,pw335]⟩

private theorem check_0101010101110 : CornerCheck form profiles criticalQ box_0101010101110 :=
  cornerCheck_leaf box_0101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt78 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0101010101111 : RayRectangle := box_010101010111.half true true

private def pw336 := cornerPower qLo qHi (17295583/33554432:ℚ) (3498037942432,3498037942459) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (15198431/33554432:ℚ) (2850036016011,2850036016038) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (16258849/33554432:ℚ) (3171579124631,3171579124659) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (18356001/33554432:ℚ) (3844009840472,3844009840500) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw37,pw39,![pw336,pw337,pw338,pw339]⟩

private theorem check_0101010101111 : CornerCheck form profiles criticalQ box_0101010101111 :=
  cornerCheck_leaf box_0101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt82 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_010101010111 : CornerCheck form profiles criticalQ box_010101010111 :=
  cornerCheck_split box_010101010111 true check_0101010101110 check_0101010101111

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw340 := cornerPower qLo qHi (73111881/134217728:ℚ) (3818142572278,3818142572306) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (64723273/134217728:ℚ) (3147487833679,3147487833707) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (52717239/134217728:ℚ) (2273691381280,2273691381305) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (77883063/134217728:ℚ) (4220533880339,4220533880366) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw340,pw341,pw342,pw343]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw100.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw100 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt60 pt56 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def box_01010101110 : RayRectangle := box_0101010111.half true false

private def pw344 := cornerPower qLo qHi (148461377/268435456:ℚ) (3911162055917,3911162055945) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (123295553/268435456:ℚ) (2913755541513,2913755541541) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (111585471/268435456:ℚ) (2487489264345,2487489264371) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (153528511/268435456:ℚ) (4124843890087,4124843890114) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw22,pw99,![pw344,pw345,pw346,pw347]⟩

private theorem check_01010101110 : CornerCheck form profiles criticalQ box_01010101110 :=
  cornerCheck_leaf box_01010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt83 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_01010101111 : RayRectangle := box_0101010111.half true true

private def pw348 := cornerPower qLo qHi (9418687/16777216:ℚ) (4005005300919,4005005300947) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (7321535/16777216:ℚ) (2686747574463,2686747574490) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (7358529/16777216:ℚ) (2708296017835,2708296017862) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (9455681/16777216:ℚ) (4029966265768,4029966265796) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw22,pw39,![pw348,pw349,pw350,pw351]⟩

private theorem check_01010101111 : CornerCheck form profiles criticalQ box_01010101111 :=
  cornerCheck_leaf box_01010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt85 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_split box_0101010111 true check_01010101110 check_01010101111

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw352 := cornerPower qLo qHi (41604297/67108864:ℚ) (4687007981626,4687007981652) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (33215689/67108864:ℚ) (3280155316614,3280155316641) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (17115959/67108864:ℚ) (1146877655179,1146877655199) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (42281783/67108864:ℚ) (4808552603710,4808552603737) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw352,pw353,pw354,pw355]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw38.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw38 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt54 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def pw356 := cornerPower qLo qHi (5480239/8388608:ℚ) (5092788578191,5092788578217) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3383087/8388608:ℚ) (2370978771359,2370978771385) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2908369/8388608:ℚ) (1865749043664,1865749043688) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (5005521/8388608:ℚ) (4411507663442,4411507663470) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw39,![pw356,pw357,pw358,pw359]⟩

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_leaf box_01010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw360 := cornerPower qLo qHi (25850505/33554432:ℚ) (6613846099396,6613846099417) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (17461897/33554432:ℚ) (3551501177175,3551501177203) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (684681/33554432:ℚ) (20941062998,20941063002) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (24481143/33554432:ℚ) (6067220600813,6067220600836) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw360,pw361,pw362,pw363]⟩

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt54 pt53 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def pw364 := cornerPower qLo qHi (3511015/4194304:ℚ) (7543931785329,7543931785346) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1413863/4194304:ℚ) (1784421212831,1784421212855) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (683289/4194304:ℚ) (563587851523,563587851537) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2780441/4194304:ℚ) (5212078350102,5212078350128) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw39,![pw364,pw365,pw366,pw367]⟩

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_leaf box_010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw368 := cornerPower qLo qHi (7867997/8388608:ℚ) (9034357784465,9034357784474) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (8909219/8388608:ℚ) (11001359287002,11001359287012) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw368,pw368,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (17973609/16777216:ℚ) (11153592604067,11153592604079) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (9585001/16777216:ℚ) (4117671150905,4117671150932) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (15580823/16777216:ℚ) (8893566242647,8893566242657) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw370,pw371,pw371,pw372]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw373 := cornerPower qLo qHi (38184833/33554432:ℚ) (12273866239835,12273866239855) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (13019009/33554432:ℚ) (2230015363641,2230015363667) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (28924031/33554432:ℚ) (7902855974775,7902855974790) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw373,pw374,pw374,pw375]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw376 := cornerPower qLo qHi (2526403/2097152:ℚ) (13433223100552,13433223100582) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (429251/2097152:ℚ) (809263333244,809263333261) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (1667901/2097152:ℚ) (6956010044571,6956010044591) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw376,pw377,pw377,pw378]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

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

private def box_100000 : RayRectangle := box_10000.half false false

private def box_1000000 : RayRectangle := box_100000.half true false

private def pw379 := cornerPower qLo qHi (15592113/67108864:ℚ) (989309163220,989309163239) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (43128143/67108864:ℚ) (4962001394461,4962001394488) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (91089585/67108864:ℚ) (16229563131863,16229563131919) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw379,pw380,pw381,pw379]⟩

private def pw382 := cornerPower qLo qHi (3257785/67108864:ℚ) (82715172924,82715172929) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (38685255/67108864:ℚ) (4176595441369,4176595441397) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (78755257/67108864:ℚ) (12887075239727,12887075239752) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (20035001/67108864:ℚ) (1472006454923,1472006454945) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw27,pw22,![pw382,pw383,pw384,pw385]⟩

private theorem check_1000000 : CornerCheck form profiles criticalQ box_1000000 :=
  cornerCheck_leaf box_1000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt97 pt10 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1000001 : RayRectangle := box_100000.half true true

private def pw386 := cornerPower qLo qHi (6677249/33554432:ℚ) (773926763964,773926763980) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (18488575/33554432:ℚ) (3888105850815,3888105850843) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (48620289/33554432:ℚ) (18000566636980,18000566637054) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw386,pw387,pw388,pw386]⟩

private def pw389 := cornerPower qLo qHi (510085/33554432:ℚ) (13133124011,13133124015) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (16267131/33554432:ℚ) (3174140095656,3174140095683) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (42453125/33554432:ℚ) (14518421777486,14518421777525) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (8898693/33554432:ℚ) (1220085041172,1220085041193) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw27,pw13,![pw389,pw390,pw391,pw392]⟩

private theorem check_1000001 : CornerCheck form profiles criticalQ box_1000001 :=
  cornerCheck_leaf box_1000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt99 pt98 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_split box_100000 true check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half false true

private def pw393 := cornerPower qLo qHi (5657079/33554432:ℚ) (595078309787,595078309802) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (14045687/33554432:ℚ) (2515105676503,2515105676530) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (36285961/33554432:ℚ) (11320637264020,11320637264032) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (11120137/33554432:ℚ) (1736956636579,1736956636602) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw393,pw394,pw395,pw396]⟩

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_leaf box_100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt100 pt11 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 false check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw397 := cornerPower qLo qHi (2219817/16777216:ℚ) (405288819883,405288819895) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (6168791/16777216:ℚ) (2047869833864,2047869833889) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (27385641/16777216:ℚ) (21741264438586,21741264438702) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw397,pw398,pw399,pw397]⟩

private def pw400 := cornerPower qLo qHi (3947347/16777216:ℚ) (1009221373468,1009221373487) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (21218477/16777216:ℚ) (14509657477725,14509657477764) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (4441261/16777216:ℚ) (1216572763870,1216572763890) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw400,pw400,pw401,pw402]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt102 pt101 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def pw403 := cornerPower qLo qHi (8899/8388608:ℚ) (193094033,193094036) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (16768317/8388608:ℚ) (29974782956082,29974782956306) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw403,pw403,pw404,pw403]⟩

private def pw405 := cornerPower qLo qHi (3092481/8388608:ℚ) (2056384956232,2056384956257) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (1101823/8388608:ℚ) (400619258878,400619258890) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (13684735/8388608:ℚ) (21720920139227,21720920139343) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw405,pw406,pw407,pw406]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def box_1010000 : RayRectangle := box_101000.half true false

private def pw408 := cornerPower qLo qHi (9076543/67108864:ℚ) (419653069812,419653069824) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (34242367/67108864:ℚ) (3442297679430,3442297679458) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (66420929/67108864:ℚ) (9838012844822,9838012844827) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (24477889/67108864:ℚ) (2021980820932,2021980820957) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (21410871/67108864:ℚ) (1635414728043,1635414728066) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (29799479/67108864:ℚ) (2761772135925,2761772135952) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (54086601/67108864:ℚ) (7104026128282,7104026128302) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (28920777/67108864:ℚ) (2633815618776,2633815618803) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw412,pw413,pw414,pw415]⟩

private theorem check_1010000 : CornerCheck form profiles criticalQ box_1010000 :=
  cornerCheck_leaf box_1010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt106 pt19 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1010001 : RayRectangle := box_101000.half true true

private def pw416 := cornerPower qLo qHi (11824243/33554432:ℚ) (1914472630625,1914472630650) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (30118797/33554432:ℚ) (8426472559166,8426472559178) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (13341581/33554432:ℚ) (2318221920219,2318221920245) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw416,pw416,pw417,pw418]⟩

private theorem check_1010001 : CornerCheck form profiles criticalQ box_1010001 :=
  cornerCheck_leaf box_1010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt101 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_split box_101000 true check_1010000 check_1010001

private def box_101001 : RayRectangle := box_10100.half true true

private def pw419 := cornerPower qLo qHi (7030929/16777216:ℚ) (2519696761312,2519696761338) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (2836625/16777216:ℚ) (597776673895,597776673909) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (18134895/16777216:ℚ) (11312642024135,11312642024148) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (5551983/16777216:ℚ) (1732954886955,1732954886979) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw419,pw420,pw421,pw422]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt103 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def box_101010000 : RayRectangle := box_10101000.half true false

private def box_1010100000 : RayRectangle := box_101010000.half false false

private def pw423 := cornerPower qLo qHi (40584127/134217728:ℚ) (1502053511513,1502053511535) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (65749951/134217728:ℚ) (3226987025206,3226987025234) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (102022209/134217728:ℚ) (6474510474067,6474510474089) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (60079169/134217728:ℚ) (2797124739629,2797124739656) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (11128419/33554432:ℚ) (1739007457030,1739007457054) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (17419875/33554432:ℚ) (3537964553336,3537964553363) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (22426013/33554432:ℚ) (5280013274241,5280013274267) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (16134557/33554432:ℚ) (3133237124464,3133237124491) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw427,pw39,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (46751291/134217728:ℚ) (1879582442867,1879582442891) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (63528507/134217728:ℚ) (3055897797954,3055897797981) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (95855045/134217728:ℚ) (5865250345783,5865250345808) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (62300613/134217728:ℚ) (2962812455450,2962812455478) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw427,pw37,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-3/16:ℚ) pw436.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw436 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := pw99.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010100000 : CornerCheck form profiles criticalQ box_1010100000 :=
  cornerCheck_leaf box_1010100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1010100001 : RayRectangle := box_101010000.half false true

private def pw437 := cornerPower qLo qHi (52918455/134217728:ℚ) (2287461721459,2287461721484) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (61307063/134217728:ℚ) (2888273108324,2888273108351) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (89687881/134217728:ℚ) (5278504737394,5278504737420) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (64522057/134217728:ℚ) (3131992895618,3131992895645) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw437,pw438,pw439,pw440]⟩

private def gap37Cap : ℚ := cornerSeparatedError qHi (-3/16:ℚ) (-1/8:ℚ) pw38.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw38 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010100001 : CornerCheck form profiles criticalQ box_1010100001 :=
  cornerCheck_leaf box_1010100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt112 pt25 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_101010000 : CornerCheck form profiles criticalQ box_101010000 :=
  cornerCheck_split box_101010000 false check_1010100000 check_1010100001

private def box_101010001 : RayRectangle := box_10101000.half true true

private def pw441 := cornerPower qLo qHi (27578035/67108864:ℚ) (2442649879501,2442649879527) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (47919437/67108864:ℚ) (5863682129291,5863682129315) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (31142221/67108864:ℚ) (2961593649018,2961593649046) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw441,pw441,pw442,pw443]⟩

private theorem check_101010001 : CornerCheck form profiles criticalQ box_101010001 :=
  cornerCheck_leaf box_101010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt107 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_split box_10101000 true check_101010000 check_101010001

private def box_10101001 : RayRectangle := box_1010100.half true true

private def pw444 := cornerPower qLo qHi (14907825/33554432:ℚ) (2764147903556,2764147903583) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (10713521/33554432:ℚ) (1637372875327,1637372875350) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (27035215/33554432:ℚ) (7100659983838,7100659983857) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (14452303/33554432:ℚ) (2631481836998,2631481837024) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw444,pw445,pw446,pw447]⟩

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_leaf box_10101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt108 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def box_1010101000 : RayRectangle := box_101010100.half true false

private def box_10101010000 : RayRectangle := box_1010101000.half true false

private def box_101010100000 : RayRectangle := box_10101010000.half false false

private def pw448 := cornerPower qLo qHi (103599295/268435456:ℚ) (2211285538871,2211285538896) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (128765119/268435456:ℚ) (3121267256376,3121267256403) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (173224769/268435456:ℚ) (4994508555828,4994508555855) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (131281729/268435456:ℚ) (3218505363624,3218505363651) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw22,pw99,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (26882211/67108864:ℚ) (2345690882794,2345690882820) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (33173667/67108864:ℚ) (3273580462896,3273580462923) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (40226653/67108864:ℚ) (4443413639355,4443413639382) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (33935197/67108864:ℚ) (3393484166823,3393484166851) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw452,pw39,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (109766459/268435456:ℚ) (2423526418061,2423526418087) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (126543675/268435456:ℚ) (3036352169451,3036352169478) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (167057605/268435456:ℚ) (4715627850552,4715627850578) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (133503173/268435456:ℚ) (3305250156266,3305250156294) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw452,pw99,![pw457,pw458,pw459,pw460]⟩

private def pw461 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap38Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-3/32:ℚ) pw461.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw461 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101010100000 : CornerCheck form profiles criticalQ box_101010100000 :=
  cornerCheck_leaf box_101010100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt116 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_101010100001 : RayRectangle := box_10101010000.half false true

private def box_1010101000010 : RayRectangle := box_101010100001.half true false

private def pw462 := cornerPower qLo qHi (217295303/536870912:ℚ) (2384491434914,2384491434940) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (259238343/536870912:ℚ) (3154143121830,3154143121857) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (327964217/536870912:ℚ) (4578774104943,4578774104970) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (269243961/536870912:ℚ) (3349259924181,3349259924208) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw452,pw124,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (229629631/536870912:ℚ) (2602551584956,2602551584983) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (254795455/536870912:ℚ) (3068896167409,3068896167437) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (315629889/536870912:ℚ) (4308858420604,4308858420632) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (273686849/536870912:ℚ) (3437278332901,3437278332929) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw37,pw124,![pw466,pw467,pw468,pw469]⟩

private def gap39Cap : ℚ := cornerSeparatedError qHi (-3/32:ℚ) (-1/16:ℚ) pw100.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw100 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101000010 : CornerCheck form profiles criticalQ box_1010101000010 :=
  cornerCheck_leaf box_1010101000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt119 pt31 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1010101000011 : RayRectangle := box_101010100001.half true true

private def pw470 := cornerPower qLo qHi (115933623/268435456:ℚ) (2642861336885,2642861336912) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (124322231/268435456:ℚ) (2952304634623,2952304634650) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (160890441/268435456:ℚ) (4442705879450,4442705879477) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (135724617/268435456:ℚ) (3392843435144,3392843435172) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw37,pw99,![pw470,pw471,pw472,pw473]⟩

private theorem check_1010101000011 : CornerCheck form profiles criticalQ box_1010101000011 :=
  cornerCheck_leaf box_1010101000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt118 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_101010100001 : CornerCheck form profiles criticalQ box_101010100001 :=
  cornerCheck_split box_101010100001 true check_1010101000010 check_1010101000011

private theorem check_10101010000 : CornerCheck form profiles criticalQ box_10101010000 :=
  cornerCheck_split box_10101010000 false check_101010100000 check_101010100001

private def box_10101010001 : RayRectangle := box_1010101000.half true true

private def box_101010100010 : RayRectangle := box_10101010001.half false false

private def pw474 := cornerPower qLo qHi (56002037/134217728:ℚ) (2502295712821,2502295712848) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (60196341/134217728:ℚ) (2805775979357,2805775979384) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (86604299/134217728:ℚ) (4993769585874,4993769585900) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (65632779/134217728:ℚ) (3217877030187,3217877030215) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw452,pw37,![pw474,pw475,pw476,pw477]⟩

private theorem check_101010100010 : CornerCheck form profiles criticalQ box_101010100010 :=
  cornerCheck_leaf box_101010100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt113 pt118 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_101010100011 : RayRectangle := box_10101010001.half false true

private def pw478 := cornerPower qLo qHi (59085619/134217728:ℚ) (2724164532370,2724164532397) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (83520717/134217728:ℚ) (4714904386684,4714904386711) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (66743501/134217728:ℚ) (3304615624705,3304615624732) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw478,pw478,pw479,pw480]⟩

private theorem check_101010100011 : CornerCheck form profiles criticalQ box_101010100011 :=
  cornerCheck_leaf box_101010100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt122 pt121 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10101010001 : CornerCheck form profiles criticalQ box_10101010001 :=
  cornerCheck_split box_10101010001 false check_101010100010 check_101010100011

private theorem check_1010101000 : CornerCheck form profiles criticalQ box_1010101000 :=
  cornerCheck_split box_1010101000 true check_10101010000 check_10101010001

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def box_10101010010 : RayRectangle := box_1010101001.half true false

private def pw481 := cornerPower qLo qHi (108074525/268435456:ℚ) (2364585900649,2364585900675) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (116463133/268435456:ℚ) (2662018779521,2662018779548) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (185526755/268435456:ℚ) (5568255926297,5568255926322) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (126806499/268435456:ℚ) (3046353536696,3046353536723) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw22,pw452,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (120408853/268435456:ℚ) (2806373325183,2806373325210) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (112020245/268435456:ℚ) (2502868349312,2502868349338) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (173192427/268435456:ℚ) (4993030656275,4993030656302) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (131249387/268435456:ℚ) (3217248742029,3217248742056) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw37,pw452,![pw485,pw486,pw487,pw488]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw100.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw100 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101010010 : CornerCheck form profiles criticalQ box_10101010010 :=
  cornerCheck_leaf box_10101010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt124 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_10101010011 : RayRectangle := box_1010101001.half true true

private def pw489 := cornerPower qLo qHi (30661617/67108864:ℚ) (2889480691674,2889480691701) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (26467313/67108864:ℚ) (2288569725541,2288569725567) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (44835855/67108864:ℚ) (5276996359646,5276996359671) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (32252943/67108864:ℚ) (3130748849173,3130748849200) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw37,pw22,![pw489,pw490,pw491,pw492]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw461.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw461 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101010011 : CornerCheck form profiles criticalQ box_10101010011 :=
  cornerCheck_leaf box_10101010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt114 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1010101001 : CornerCheck form profiles criticalQ box_1010101001 :=
  cornerCheck_split box_1010101001 true check_10101010010 check_10101010011

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def box_101010101000 : RayRectangle := box_10101010100.half true false

private def box_1010101010000 : RayRectangle := box_101010101000.half true false

private def pw493 := cornerPower qLo qHi (241963959/536870912:ℚ) (2827574518051,2827574518078) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (250352567/536870912:ℚ) (2984514346336,2984514346363) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (303295561/536870912:ℚ) (4045043953028,4045043953055) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (278129737/536870912:ℚ) (3526136569315,3526136569343) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw99,pw124,![pw493,pw494,pw495,pw496]⟩

private theorem check_1010101010000 : CornerCheck form profiles criticalQ box_1010101010000 :=
  cornerCheck_leaf box_1010101010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt120 pt36 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1010101010001 : RayRectangle := box_101010101000.half true true

private def pw497 := cornerPower qLo qHi (122100787/268435456:ℚ) (2869131052885,2869131052912) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (154723277/268435456:ℚ) (4175836429734,4175836429761) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (137946061/268435456:ℚ) (3481279408254,3481279408282) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw99,pw99,![pw497,pw497,pw498,pw499]⟩

private theorem check_1010101010001 : CornerCheck form profiles criticalQ box_1010101010001 :=
  cornerCheck_leaf box_1010101010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt121 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_101010101000 : CornerCheck form profiles criticalQ box_101010101000 :=
  cornerCheck_split box_101010101000 true check_1010101010000 check_1010101010001

private def box_101010101001 : RayRectangle := box_10101010100.half true true

private def box_1010101010010 : RayRectangle := box_101010101001.half true false

private def pw500 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (234104861/536870912:ℚ) (2683399288634,2683399288661) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (242493469/536870912:ℚ) (2837388253294,2837388253321) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (327931875/536870912:ℚ) (4578058462493,4578058462520) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (269211619/536870912:ℚ) (3348622287214,3348622287241) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw37,pw500,![pw501,pw502,pw503,pw504]⟩

private def pw505 := cornerPower qLo qHi (246439189/536870912:ℚ) (2910910931055,2910910931082) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (238050581/536870912:ℚ) (2755435495140,2755435495167) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (315597547/536870912:ℚ) (4308158647978,4308158648005) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (273654507/536870912:ℚ) (3436634561582,3436634561610) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw99,pw500,![pw505,pw506,pw507,pw508]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (3/64:ℚ) pw125.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw125 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101010010 : CornerCheck form profiles criticalQ box_1010101010010 :=
  cornerCheck_leaf box_1010101010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt129 pt128 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1010101010011 : RayRectangle := box_101010101001.half true true

private def pw509 := cornerPower qLo qHi (62169201/134217728:ℚ) (2952913308640,2952913308668) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (57974897/134217728:ℚ) (2643445640476,2643445640503) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (80437135/134217728:ℚ) (4441998161156,4441998161183) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (67854223/134217728:ℚ) (3392202748120,3392202748148) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw99,pw37,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (3/64:ℚ) (1/16:ℚ) pw513.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw513 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101010011 : CornerCheck form profiles criticalQ box_1010101010011 :=
  cornerCheck_leaf box_1010101010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt123 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_101010101001 : CornerCheck form profiles criticalQ box_101010101001 :=
  cornerCheck_split box_101010101001 true check_1010101010010 check_1010101010011

private theorem check_10101010100 : CornerCheck form profiles criticalQ box_10101010100 :=
  cornerCheck_split box_10101010100 true check_101010101000 check_101010101001

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def box_1010101010100 : RayRectangle := box_101010101010.half true false

private def box_10101010101000 : RayRectangle := box_1010101010100.half false false

private def pw514 := cornerPower qLo qHi (248131123/536870912:ℚ) (2942649835779,2942649835806) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (297128397/536870912:ℚ) (3915456265233,3915456265260) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (280351181/536870912:ℚ) (3570878869675,3570878869703) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw124,pw124,![pw514,pw514,pw515,pw516]⟩

private theorem check_10101010101000 : CornerCheck form profiles criticalQ box_10101010101000 :=
  cornerCheck_leaf box_10101010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt127 pt42 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10101010101001 : RayRectangle := box_1010101010100.half false true

private def box_101010101010010 : RayRectangle := box_10101010101001.half false false

private def pw517 := cornerPower qLo qHi (251214705/536870912:ℚ) (3000820607796,3000820607824) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (247020401/536870912:ℚ) (2921799532087,2921799532114) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (294044815/536870912:ℚ) (3851248055190,3851248055217) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (281461903/536870912:ℚ) (3593328013344,3593328013371) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw157,pw124,![pw517,pw518,pw519,pw520]⟩

private theorem check_101010101010010 : CornerCheck form profiles criticalQ box_101010101010010 :=
  cornerCheck_leaf box_101010101010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt132 pt46 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_101010101010011 : RayRectangle := box_10101010101001.half false true

private def pw521 := cornerPower qLo qHi (254298287/536870912:ℚ) (3059410570035,3059410570062) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (245909679/536870912:ℚ) (2901003998423,2901003998451) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (290961233/536870912:ℚ) (3787432521545,3787432521573) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (282572625/536870912:ℚ) (3615829038894,3615829038921) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw39,pw124,![pw521,pw522,pw523,pw524]⟩

private theorem check_101010101010011 : CornerCheck form profiles criticalQ box_101010101010011 :=
  cornerCheck_leaf box_101010101010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt133 pt49 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_10101010101001 : CornerCheck form profiles criticalQ box_10101010101001 :=
  cornerCheck_split box_10101010101001 false check_101010101010010 check_101010101010011

private theorem check_1010101010100 : CornerCheck form profiles criticalQ box_1010101010100 :=
  cornerCheck_split box_1010101010100 false check_10101010101000 check_10101010101001

private def box_1010101010101 : RayRectangle := box_101010101010.half true true

private def box_10101010101010 : RayRectangle := box_1010101010101.half false false

private def pw525 := cornerPower qLo qHi (125184369/268435456:ℚ) (2984819898733,2984819898761) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (120990065/268435456:ℚ) (2827874039367,2827874039394) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (151639695/268435456:ℚ) (4044702126088,4044702126116) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (139056783/268435456:ℚ) (3525811631552,3525811631579) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw124,pw99,![pw525,pw526,pw527,pw528]⟩

private theorem check_10101010101010 : CornerCheck form profiles criticalQ box_10101010101010 :=
  cornerCheck_leaf box_10101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt128 pt132 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10101010101011 : RayRectangle := box_1010101010101.half false true

private def pw529 := cornerPower qLo qHi (128267951/268435456:ℚ) (3102187892063,3102187892090) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (119879343/268435456:ℚ) (2786837989175,2786837989202) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (148556113/268435456:ℚ) (3915118521598,3915118521626) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (140167505/268435456:ℚ) (3570552416220,3570552416247) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw39,pw99,![pw529,pw530,pw531,pw532]⟩

private theorem check_10101010101011 : CornerCheck form profiles criticalQ box_10101010101011 :=
  cornerCheck_leaf box_10101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt135 pt134 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1010101010101 : CornerCheck form profiles criticalQ box_1010101010101 :=
  cornerCheck_split box_1010101010101 false check_10101010101010 check_10101010101011

private theorem check_101010101010 : CornerCheck form profiles criticalQ box_101010101010 :=
  cornerCheck_split box_101010101010 true check_1010101010100 check_1010101010101

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw533 := cornerPower qLo qHi (3981937/8388608:ℚ) (3069822339788,3069822339816) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (3588721/8388608:ℚ) (2603423100979,2603423101006) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (4930959/8388608:ℚ) (4307808777395,4307808777422) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (4275599/8388608:ℚ) (3436312692612,3436312692640) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw124,pw37,![pw533,pw534,pw535,pw536]⟩

private theorem check_1010101010110 : CornerCheck form profiles criticalQ box_1010101010110 :=
  cornerCheck_leaf box_1010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt131 pt135 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private def pw537 := cornerPower qLo qHi (65252783/134217728:ℚ) (3188398215056,3188398215084) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (56864175/134217728:ℚ) (2563626362117,2563626362144) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (77353553/134217728:ℚ) (4175144709601,4175144709629) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (68964945/134217728:ℚ) (3480632607444,3480632607472) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw39,pw37,![pw537,pw538,pw539,pw540]⟩

private theorem check_1010101010111 : CornerCheck form profiles criticalQ box_1010101010111 :=
  cornerCheck_leaf box_1010101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt137 pt136 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_101010101011 : CornerCheck form profiles criticalQ box_101010101011 :=
  cornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : CornerCheck form profiles criticalQ box_10101010101 :=
  cornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def box_101010101100 : RayRectangle := box_10101010110.half true false

private def pw541 := cornerPower qLo qHi (126576017/268435456:ℚ) (3037582240013,3037582240040) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (109798801/268435456:ℚ) (2424658300681,2424658300708) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (167025263/268435456:ℚ) (4714180963785,4714180963812) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (133470831/268435456:ℚ) (3303981138107,3303981138135) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw99,pw452,![pw541,pw542,pw543,pw544]⟩

private theorem check_101010101100 : CornerCheck form profiles criticalQ box_101010101100 :=
  cornerCheck_leaf box_101010101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt125 pt131 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_101010101101 : RayRectangle := box_10101010110.half true true

private def pw545 := cornerPower qLo qHi (2012713/4194304:ℚ) (3123131306978,3123131307006) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (1619497/4194304:ℚ) (2212926977398,2212926977424) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (2705879/4194304:ℚ) (4992291767035,4992291767061) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (2050519/4194304:ℚ) (3216620499151,3216620499179) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw99,pw22,![pw545,pw546,pw547,pw548]⟩

private theorem check_101010101101 : CornerCheck form profiles criticalQ box_101010101101 :=
  cornerCheck_leaf box_101010101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt126 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_10101010110 : CornerCheck form profiles criticalQ box_10101010110 :=
  cornerCheck_split box_10101010110 true check_101010101100 check_101010101101

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half true false

private def box_1010101011100 : RayRectangle := box_101010101110.half false false

private def pw549 := cornerPower qLo qHi (129659599/268435456:ℚ) (3155702486341,3155702486369) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (108688079/268435456:ℚ) (2385897866337,2385897866363) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (163941681/268435456:ℚ) (4576985076229,4576985076256) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (134581553/268435456:ℚ) (3347665915779,3347665915807) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw124,pw452,![pw549,pw550,pw551,pw552]⟩

private theorem check_1010101011100 : CornerCheck form profiles criticalQ box_1010101011100 :=
  cornerCheck_leaf box_1010101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt139 pt137 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1010101011101 : RayRectangle := box_101010101110.half false true

private def pw553 := cornerPower qLo qHi (132743181/268435456:ℚ) (3275477575485,3275477575512) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (107577357/268435456:ℚ) (2347368451156,2347368451182) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (160858099/268435456:ℚ) (4441290484475,4441290484502) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (135692275/268435456:ℚ) (3391562105753,3391562105780) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw39,pw452,![pw553,pw554,pw555,pw556]⟩

private theorem check_1010101011101 : CornerCheck form profiles criticalQ box_1010101011101 :=
  cornerCheck_leaf box_1010101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt141 pt138 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_101010101110 : CornerCheck form profiles criticalQ box_101010101110 :=
  cornerCheck_split box_101010101110 false check_1010101011100 check_1010101011101

private def box_101010101111 : RayRectangle := box_10101010111.half true true

private def pw557 := cornerPower qLo qHi (33745199/67108864:ℚ) (3363419862751,3363419862779) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (25356591/67108864:ℚ) (2138226714070,2138226714095) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (41752273/67108864:ℚ) (4713457581855,4713457581882) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (33363665/67108864:ℚ) (3303346696476,3303346696503) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw39,pw22,![pw557,pw558,pw559,pw560]⟩

private theorem check_101010101111 : CornerCheck form profiles criticalQ box_101010101111 :=
  cornerCheck_leaf box_101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt140 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_10101010111 : CornerCheck form profiles criticalQ box_10101010111 :=
  cornerCheck_split box_10101010111 true check_101010101110 check_101010101111

private theorem check_1010101011 : CornerCheck form profiles criticalQ box_1010101011 :=
  cornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : CornerCheck form profiles criticalQ box_101010101 :=
  cornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : CornerCheck form profiles criticalQ box_10101010 :=
  cornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def pw561 := cornerPower qLo qHi (1028101/2097152:ℚ) (3230761639778,3230761639806) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (634885/2097152:ℚ) (1504900319055,1504900319077) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (1593339/2097152:ℚ) (6469631495290,6469631495312) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (937979/2097152:ℚ) (2793545733450,2793545733477) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw561,pw562,pw563,pw564]⟩

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_leaf box_101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt126 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_101010111 : RayRectangle := box_10101011.half false true

private def pw565 := cornerPower qLo qHi (17991407/33554432:ℚ) (3723700992769,3723700992797) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (9602799/33554432:ℚ) (1376598751243,1376598751264) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (23951633/33554432:ℚ) (5860546160650,5860546160674) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (15563025/33554432:ℚ) (2959156591450,2959156591477) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw39,pw13,![pw565,pw566,pw567,pw568]⟩

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_leaf box_101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt144 pt143 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def pw569 := cornerPower qLo qHi (535795/1048576:ℚ) (3450030566318,3450030566346) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (142579/1048576:ℚ) (423213684263,423213684275) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1037069/1048576:ℚ) (9826626436134,9826626436138) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (381709/1048576:ℚ) (2015632946844,2015632946869) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw569,pw570,pw571,pw572]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt115 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half false true

private def pw573 := cornerPower qLo qHi (10114511/16777216:ℚ) (4483992305293,4483992305320) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (1725903/16777216:ℚ) (271973738594,271973738603) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (15051313/16777216:ℚ) (8419302943952,8419302943964) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (6662705/16777216:ℚ) (2313769977531,2313769977557) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw39,pw3,![pw573,pw574,pw575,pw576]⟩

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_leaf box_1010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt146 pt145 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw577 := cornerPower qLo qHi (144821/262144:ℚ) (3904288321035,3904288321063) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (51787/262144:ℚ) (765033634220,765033634237) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (379467/262144:ℚ) (17972107679612,17972107679685) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw577,pw578,pw579,pw578]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt105 pt109 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw580 := cornerPower qLo qHi (16299473/33554432:ℚ) (3184148236148,3184148236175) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (477743/33554432:ℚ) (11838009471,11838009475) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (42420783/33554432:ℚ) (14500895131356,14500895131395) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (8866351/33554432:ℚ) (1213064224972,1213064224992) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw13,pw27,![pw580,pw581,pw582,pw583]⟩

private def pw584 := cornerPower qLo qHi (22466637/33554432:ℚ) (5295180795048,5295180795074) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (2699187/33554432:ℚ) (184175445280,184175445287) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (36253619/33554432:ℚ) (11304648869197,11304648869209) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (11087795/33554432:ℚ) (1728956544957,1728956544980) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw39,pw27,![pw584,pw585,pw586,pw587]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt149 pt147 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw588 := cornerPower qLo qHi (6176063/8388608:ℚ) (6155092256576,6155092256599) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (2212545/8388608:ℚ) (1209559427308,1209559427328) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (10601153/8388608:ℚ) (14492134738689,14492134738728) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw39,pw0,![pw588,pw589,pw590,pw589]⟩

private def gap45Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw36.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt148 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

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

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def pw591 := cornerPower qLo qHi (506358959/1073741824:ℚ) (3038104216011,3038104216038) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (497970351/1073741824:ℚ) (2958719162555,2958719162583) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (575771473/1073741824:ℚ) (3724177166356,3724177166384) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (567382865/1073741824:ℚ) (3638546224538,3638546224566) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw39,pw157,![pw591,pw592,pw593,pw594]⟩

private def pw595 := cornerPower qLo qHi (512526123/1073741824:ℚ) (3096960168231,3096960168258) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (495748907/1073741824:ℚ) (2937826814609,2937826814637) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (569604309/1073741824:ℚ) (3661151136243,3661151136271) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw595,pw596,pw597,pw597]⟩

private theorem check_1100000000000000 : CornerCheck form profiles criticalQ box_1100000000000000 :=
  cornerCheck_leaf box_1100000000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt152 pt73 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def pw598 := cornerPower qLo qHi (257381869/536870912:ℚ) (3118417605239,3118417605267) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (244798957/536870912:ℚ) (2880263337327,2880263337355) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (287877651/536870912:ℚ) (3724011386221,3724011386249) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (283683347/536870912:ℚ) (3638381861587,3638381861615) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw157,pw124,![pw598,pw599,pw600,pw601]⟩

private theorem check_1100000000000001 : CornerCheck form profiles criticalQ box_1100000000000001 :=
  cornerCheck_leaf box_1100000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt134 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_110000000000000 : CornerCheck form profiles criticalQ box_110000000000000 :=
  cornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def pw602 := cornerPower qLo qHi (518693287/1073741824:ℚ) (3156231863214,3156231863242) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (493527463/1073741824:ℚ) (2916989158291,2916989158318) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (563437145/1073741824:ℚ) (3598523022338,3598523022366) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (571825753/1073741824:ℚ) (3683807676412,3683807676440) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw124,pw157,![pw602,pw603,pw604,pw605]⟩

private theorem check_1100000000000010 : CornerCheck form profiles criticalQ box_1100000000000010 :=
  cornerCheck_leaf box_1100000000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt153 pt77 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def pw606 := cornerPower qLo qHi (260465451/536870912:ℚ) (3177839632177,3177839632205) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (243688235/536870912:ℚ) (2859577651995,2859577652023) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (284794069/536870912:ℚ) (3660986397156,3660986397184) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw124,pw124,![pw606,pw607,pw608,pw608]⟩

private theorem check_1100000000000011 : CornerCheck form profiles criticalQ box_1100000000000011 :=
  cornerCheck_leaf box_1100000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt154 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_110000000000001 : CornerCheck form profiles criticalQ box_110000000000001 :=
  cornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : CornerCheck form profiles criticalQ box_11000000000000 :=
  cornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw609 := cornerPower qLo qHi (131351533/268435456:ℚ) (3221218157398,3221218157426) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (118768621/268435456:ℚ) (2746023749741,2746023749768) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (145472531/268435456:ℚ) (3787098896547,3787098896575) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (141278227/268435456:ℚ) (3615501074722,3615501074750) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw124,pw99,![pw609,pw610,pw611,pw612]⟩

private theorem check_11000000000001 : CornerCheck form profiles criticalQ box_11000000000001 :=
  cornerCheck_leaf box_11000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt136 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def pw613 := cornerPower qLo qHi (531027615/1073741824:ℚ) (3276014280537,3276014280565) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (489084575/1073741824:ℚ) (2875478329339,2875478329366) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (551102817/1073741824:ℚ) (3474467779147,3474467779175) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (576268641/1073741824:ℚ) (3729275309247,3729275309274) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw99,pw157,![pw613,pw614,pw615,pw616]⟩

private theorem check_110000000000100 : CornerCheck form profiles criticalQ box_110000000000100 :=
  cornerCheck_leaf box_110000000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt155 pt82 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def pw617 := cornerPower qLo qHi (266632615/536870912:ℚ) (3297920510276,3297920510304) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (241466791/536870912:ℚ) (2818371624741,2818371624768) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (278626905/536870912:ℚ) (3536131983758,3536131983786) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (287015513/536870912:ℚ) (3706350272170,3706350272198) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw99,pw124,![pw617,pw618,pw619,pw620]⟩

private theorem check_110000000000101 : CornerCheck form profiles criticalQ box_110000000000101 :=
  cornerCheck_leaf box_110000000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt156 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11000000000010 : CornerCheck form profiles criticalQ box_11000000000010 :=
  cornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def pw621 := cornerPower qLo qHi (134435115/268435456:ℚ) (3341894383898,3341894383926) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (117657899/268435456:ℚ) (2705432179679,2705432179706) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (142388949/268435456:ℚ) (3660656927191,3660656927218) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw99,pw99,![pw621,pw622,pw623,pw623]⟩

private theorem check_11000000000011 : CornerCheck form profiles criticalQ box_11000000000011 :=
  cornerCheck_leaf box_11000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt157 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw624 := cornerPower qLo qHi (68336365/134217728:ℚ) (3430485189463,3430485189490) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (55753453/134217728:ℚ) (2484713949758,2484713949784) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (74269971/134217728:ℚ) (3914443066588,3914443066615) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (70075667/134217728:ℚ) (3569899542355,3569899542383) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw99,pw37,![pw624,pw625,pw626,pw627]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt138 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def pw628 := cornerPower qLo qHi (278966943/536870912:ℚ) (3542974358030,3542974358058) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (237023903/536870912:ℚ) (2736623894742,2736623894769) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (266292577/536870912:ℚ) (3291256873685,3291256873713) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (291458401/536870912:ℚ) (3797694920042,3797694920069) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw37,pw124,![pw628,pw629,pw630,pw631]⟩

private theorem check_1100000000100 : CornerCheck form profiles criticalQ box_1100000000100 :=
  cornerCheck_leaf box_1100000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt159 pt85 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def pw632 := cornerPower qLo qHi (140602279/268435456:ℚ) (3588122113597,3588122113625) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (115436455/268435456:ℚ) (2624920539592,2624920539619) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (136221785/268435456:ℚ) (3412562765503,3412562765531) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (144610393/268435456:ℚ) (3751587532016,3751587532043) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw37,pw99,![pw632,pw633,pw634,pw635]⟩

private theorem check_1100000000101 : CornerCheck form profiles criticalQ box_1100000000101 :=
  cornerCheck_leaf box_1100000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt160 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw636 := cornerPower qLo qHi (71419947/134217728:ℚ) (3679048854051,3679048854079) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (54642731/134217728:ℚ) (2406715859169,2406715859195) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (71186389/134217728:ℚ) (3659998020091,3659998020119) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw636,pw637,pw638,pw638]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt161 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def pw639 := cornerPower qLo qHi (17643495/33554432:ℚ) (3610218696321,3610218696348) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (12400615/33554432:ℚ) (2064477449592,2064477449617) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (20105241/33554432:ℚ) (4440582849409,4440582849436) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (16959513/33554432:ℚ) (3390921508044,3390921508072) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw99,pw22,![pw639,pw640,pw641,pw642]⟩

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_leaf box_11000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt143 pt161 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def pw643 := cornerPower qLo qHi (36828781/67108864:ℚ) (3863408148635,3863408148663) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (24245869/67108864:ℚ) (1991687966089,1991687966113) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (38668691/67108864:ℚ) (4173761396218,4173761396245) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (34474387/67108864:ℚ) (3479339138898,3479339138926) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw37,pw22,![pw643,pw644,pw645,pw646]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt165 pt164 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def pw647 := cornerPower qLo qHi (152936607/268435456:ℚ) (4099667208302,4099667208329) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (110993567/268435456:ℚ) (2466608373698,2466608373724) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (123887457/268435456:ℚ) (2935957175206,2935957175233) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (149053281/268435456:ℚ) (3935905972914,3935905972942) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw22,pw99,![pw647,pw648,pw649,pw650]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt163 pt88 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private def pw651 := cornerPower qLo qHi (77587111/134217728:ℚ) (4195142785114,4195142785142) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (52421287/134217728:ℚ) (2253493543170,2253493543195) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (65019225/134217728:ℚ) (3170329297224,3170329297252) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (73407833/134217728:ℚ) (3842668082087,3842668082115) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw651,pw652,pw653,pw654]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw655 := cornerPower qLo qHi (39912363/67108864:ℚ) (4388515483320,4388515483347) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (23135147/67108864:ℚ) (1849024900554,1849024900578) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (35585109/67108864:ℚ) (3658680337225,3658680337253) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw655,pw656,pw657,pw657]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt166 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw658 := cornerPower qLo qHi (9766599/16777216:ℚ) (4242003248352,4242003248380) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (4523719/16777216:ℚ) (1252566718834,1252566718855) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (11204921/16777216:ℚ) (5273980081489,5273980081515) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (8059193/16777216:ℚ) (3128261303558,3128261303585) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw658,pw659,pw660,pw661]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt145 pt166 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw662 := cornerPower qLo qHi (21074989/33554432:ℚ) (4784816160919,4784816160946) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (8492077/33554432:ℚ) (1132911192880,1132911192900) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (20868051/33554432:ℚ) (4710564463866,4710564463893) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (16673747/33554432:ℚ) (3300809379657,3300809379684) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw662,pw663,pw664,pw665]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt166 pt170 pt169 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw666 := cornerPower qLo qHi (46079527/67108864:ℚ) (5510870441206,5510870441231) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (20913703/67108864:ℚ) (1575636019362,1575636019385) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (29417945/67108864:ℚ) (2705938086219,2705938086246) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (37806553/67108864:ℚ) (4027235715596,4027235715624) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw666,pw667,pw668,pw669]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt169 pt90 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw670 := cornerPower qLo qHi (24158571/33554432:ℚ) (5941001888765,5941001888788) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (7381355/33554432:ℚ) (907207828167,907207828185) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (17784469/33554432:ℚ) (3656045496886,3656045496914) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw670,pw671,pw672,pw672]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt171 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw673 := cornerPower qLo qHi (5828151/8388608:ℚ) (5614663711074,5614663711099) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (585271/8388608:ℚ) (146979147274,146979147281) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (6754761/8388608:ℚ) (7093929461551,7093929461571) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (3609033/8388608:ℚ) (2626816564530,2626816564556) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw673,pw674,pw675,pw676]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt147 pt171 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw677 := cornerPower qLo qHi (13198093/16777216:ℚ) (6836488691906,6836488691926) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (615181/16777216:ℚ) (53020329397,53020329402) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (11967731/16777216:ℚ) (5854276081043,5854276081067) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (7773427/16777216:ℚ) (2954284698052,2954284698079) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw677,pw678,pw679,pw680]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt174 pt173 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def pw681 := cornerPower qLo qHi (30325735/33554432:ℚ) (8518419750368,8518419750380) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (5159911/33554432:ℚ) (514345348844,514345348857) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (11617305/33554432:ℚ) (1861640168363,1861640168387) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (20005913/33554432:ℚ) (4405861791638,4405861791665) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw681,pw682,pw683,pw684]⟩

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_leaf box_110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt173 pt92 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110011 : RayRectangle := box_11001.half true true

private def pw685 := cornerPower qLo qHi (16281675/16777216:ℚ) (9535917769630,9535917769636) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (495541/16777216:ℚ) (37633748657,37633748662) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (8884149/16777216:ℚ) (3650777918239,3650777918267) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw685,pw686,pw687,pw687]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt175 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw688 := cornerPower qLo qHi (28633801/33554432:ℚ) (7777539459117,7777539459133) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (4920631/33554432:ℚ) (477057415952,477057415965) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (30086455/33554432:ℚ) (8412135581359,8412135581372) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (13309239/33554432:ℚ) (2309321194062,2309321194088) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw13,pw27,![pw688,pw689,pw690,pw691]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt150 pt175 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw692 := cornerPower qLo qHi (3858927/4194304:ℚ) (8762638811507,8762638811518) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (1383953/4194304:ℚ) (1724961612645,1724961612669) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (4529681/4194304:ℚ) (11296657799589,11296657799602) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw692,pw693,pw694,pw693]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt151 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def pw695 := cornerPower qLo qHi (9259645/8388608:ℚ) (11695045696444,11695045696459) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (3323267/8388608:ℚ) (2304875571406,2304875571432) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (7517571/8388608:ℚ) (8404970471890,8404970471903) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw695,pw696,pw697,pw696]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt179 pt177 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw698 := cornerPower qLo qHi (42660063/33554432:ℚ) (14630749589790,14630749589830) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (717023/33554432:ℚ) (22530404882,22530404886) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (24448801/33554432:ℚ) (6054521408896,6054521408920) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw698,pw699,pw699,pw700]⟩

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_leaf box_11100 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt176 pt96 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half true true

private def pw701 := cornerPower qLo qHi (22448839/16777216:ℚ) (15865601082521,15865601082573) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (2716985/16777216:ℚ) (558311906543,558311906557) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (11105593/16777216:ℚ) (5200072073027,5200072073053) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw701,pw702,pw702,pw703]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt177 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pw704 := cornerPower qLo qHi (12343227/8388608:ℚ) (18444196179007,18444196179086) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (4433989/8388608:ℚ) (3640251172775,3640251172803) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw704,pw705,pw705,pw705]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt180 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)], ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)], ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)], ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)], ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)], ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)], ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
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

end HlawkaSeamLowBoxChart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)], ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)], ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)], ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)], ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)], ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)], ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaSeamLowBoxChart0.center x y,?_⟩
  intro j
  have H := HlawkaSeamLowBoxChart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

