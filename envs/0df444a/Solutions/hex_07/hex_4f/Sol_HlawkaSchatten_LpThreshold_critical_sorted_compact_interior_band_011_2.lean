-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_011_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:37.378328+00:00
-- url     : https://prove2.me/submissions/31fca081-5967-48ba-ba23-e3985108e366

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

namespace HlawkaCompactBox011Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(997545/2097152:ℚ), (380865/1048576:ℚ), (389019/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)] ![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)] ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)] ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)] ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)],
  cornerProfileOf 2 ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)],
  cornerProfileOf 2 ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)] ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)] ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]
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

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1064773/8388608:ℚ) (379478797899,379478797910) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (15712443/8388608:ℚ) (27038810128389,27038810128573) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (270649/8388608:ℚ) (43288408232,43288408237) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3923655/8388608:ℚ) (2998912693327,2998912693355) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12853561/8388608:ℚ) (19667390776127,19667390776219) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (17417/4194304:ℚ) (1679252970,1679252973) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2079735/4194304:ℚ) (3289562608090,3289562608118) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (6308873/4194304:ℚ) (19098575773376,19098575773462) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (85641/524288:ℚ) (565993873124,565993873138) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (176503/524288:ℚ) (1780743943076,1780743943099) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (609929/524288:ℚ) (12710038911571,12710038911594) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw12]⟩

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

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (1606071/8388608:ℚ) (727973454656,727973454672) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (6782537/8388608:ℚ) (7140219473175,7140219473194) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (9994679/8388608:ℚ) (13200253849492,13200253849519) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (1352839/4194304:ℚ) (1663901336952,1663901336975) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (2841465/4194304:ℚ) (5394546684533,5394546684558) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (744313/4194304:ℚ) (645423601575,645423601590) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (3449991/4194304:ℚ) (7337172044592,7337172044611) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw23 := cornerPower qLo qHi (1134441/8388608:ℚ) (419578692451,419578692463) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (7254167/8388608:ℚ) (7943010563091,7943010563106) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9523049/8388608:ℚ) (12226704958993,12226704959013) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (2469863/8388608:ℚ) (1439984809017,1439984809039) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1724441/8388608:ℚ) (814826022983,814826023000) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5918745/8388608:ℚ) (5753619669677,5753619669702) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6664167/8388608:ℚ) (6943724198422,6943724198442) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw30 := cornerPower qLo qHi (3840119/16777216:ℚ) (966116058155,966116058173) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (4548489/16777216:ℚ) (1263454633035,1263454633056) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (8742793/16777216:ℚ) (3559140564232,3559140564259) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (16423031/16777216:ℚ) (9667469553509,9667469553515) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (6510963/16777216:ℚ) (2230807342899,2230807342924) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (10266253/16777216:ℚ) (4591080680075,4591080680102) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6071949/16777216:ℚ) (1997149515544,1997149515568) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (10705267/16777216:ℚ) (4906121789687,4906121789713) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw40 := cornerPower qLo qHi (5175541/16777216:ℚ) (1550450792344,1550450792367) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (7407371/16777216:ℚ) (2736842926073,2736842926100) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (13564149/16777216:ℚ) (7139447785691,7139447785711) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw40,pw41,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1568787/4194304:ℚ) (2104112605489,2104112605514) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (1576941/4194304:ℚ) (2121472774186,2121472774211) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (2625517/4194304:ℚ) (4759345062090,4759345062117) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (2617363/4194304:ℚ) (4735939061264,4735939061291) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw47 := cornerPower qLo qHi (11450689/33554432:ℚ) (1819499948752,1819499948776) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (13715135/33554432:ℚ) (2421938604535,2421938604561) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (17909439/33554432:ℚ) (3696847947755,3696847947783) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (24033601/33554432:ℚ) (5892366189690,5892366189714) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (14121533/33554432:ℚ) (2536665727832,2536665727859) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (19432899/33554432:ℚ) (4207531759086,4207531759113) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (15238595/33554432:ℚ) (2861982578690,2861982578717) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (18315837/33554432:ℚ) (3830687385499,3830687385527) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt9 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw57 := cornerPower qLo qHi (12786111/33554432:ℚ) (2167118252323,2167118252348) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16574017/33554432:ℚ) (3269572259080,3269572259107) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (21174719/33554432:ℚ) (4820753258104,4820753258130) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw57,pw58,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (6942859/16777216:ℚ) (2469855875629,2469855875655) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (7737205/16777216:ℚ) (2932495634770,2932495634798) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (9834357/16777216:ℚ) (4288743035043,4288743035070) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (9040011/16777216:ℚ) (3752812230470,3752812230498) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw64 := cornerPower qLo qHi (26671829/67108864:ℚ) (2316661550050,2316661550076) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (32048427/67108864:ℚ) (3099342442376,3099342442404) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (36242731/67108864:ℚ) (3766422740064,3766422740092) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (39254741/67108864:ℚ) (4274463530782,4274463530810) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (29342673/67108864:ℚ) (2694972478163,2694972478190) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (37766191/67108864:ℚ) (4020423380748,4020423380775) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33571887/67108864:ℚ) (3336082073986,3336082074013) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33536977/67108864:ℚ) (3330585428983,3330585429010) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw74 := cornerPower qLo qHi (28007251/67108864:ℚ) (2503178537273,2503178537299) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (34907309/67108864:ℚ) (3548844501608,3548844501635) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (36395859/67108864:ℚ) (3791676019593,3791676019621) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw74,pw75,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (14553429/33554432:ℚ) (2660725527765,2660725527791) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16903851/33554432:ℚ) (3373299115446,3373299115474) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (19001003/33554432:ℚ) (4060284616528,4060284616555) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (16650581/33554432:ℚ) (3293543624997,3293543625024) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := pw72.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw81 := cornerPower qLo qHi (3805285/8388608:ℚ) (2856788418276,2856788418303) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (4583323/8388608:ℚ) (3836475136070,3836475136098) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw81,pw82,pw82,pw81]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def pw83 := cornerPower qLo qHi (2941493/8388608:ℚ) (1899540546871,1899540546895) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (9641419/8388608:ℚ) (12468455453959,12468455453980) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (7135797/8388608:ℚ) (7738565871203,7738565871219) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw83,pw84,pw83,pw85]⟩

private def pw86 := cornerPower qLo qHi (1010275/2097152:ℚ) (3142427484190,3142427484217) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2135453/2097152:ℚ) (10291009450391,10291009450396) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (38301/2097152:ℚ) (17565876015,17565876018) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw86,pw87,pw88,pw86]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt21 pt5 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def pw89 := cornerPower qLo qHi (4276915/8388608:ℚ) (3437989216260,3437989216287) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (12500301/8388608:ℚ) (18817588104697,18817588104780) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw89,pw90,pw89,pw89]⟩

private def pw91 := cornerPower qLo qHi (2688261/4194304:ℚ) (4940870994184,4940870994211) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (5700347/4194304:ℚ) (16262323832078,16262323832135) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (591109/4194304:ℚ) (447928879817,447928879830) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw91,pw92,pw93,pw93]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw94 := cornerPower qLo qHi (9181807/16777216:ℚ) (3846537007315,3846537007343) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (15984017/16777216:ℚ) (9261086853130,9261086853138) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (3401105/16777216:ℚ) (797008069976,797008069993) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (4987503/16777216:ℚ) (1462121775926,1462121775948) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw94,pw95,pw96,pw97]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt22 pt9 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half true false

private def box_01101000 : RayRectangle := box_0110100.half false false

private def pw98 := cornerPower qLo qHi (3589337/8388608:ℚ) (2604131416183,2604131416210) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (5847847/8388608:ℚ) (5644767339034,5644767339058) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2702119/8388608:ℚ) (1660433718594,1660433718617) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4637913/8388608:ℚ) (3909151271070,3909151271098) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (15456955/33554432:ℚ) (2927254578860,2927254578887) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (22291781/33554432:ℚ) (5230010235616,5230010235642) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (13903173/33554432:ℚ) (2474778557064,2474778557090) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw102,pw103,pw104,pw102]⟩

private def gap10Cap : ℚ := pw55.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt26 pt13 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half false true

private def box_011010010 : RayRectangle := box_01101001.half true false

private def box_0110100100 : RayRectangle := box_011010010.half false false

private def pw105 := cornerPower qLo qHi (3697311/8388608:ℚ) (2729380807268,2729380807295) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (5215585/8388608:ℚ) (4708521374100,4708521374127) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (3642721/8388608:ℚ) (2665785240793,2665785240819) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (4221599/8388608:ℚ) (3367779906473,3367779906501) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (30678095/67108864:ℚ) (2891942286021,2891942286048) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (40625073/67108864:ℚ) (4513368439374,4513368439401) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32236465/67108864:ℚ) (3128214085553,3128214085581) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw109,pw110,pw111,pw109]⟩

private def gap11Cap : ℚ := pw72.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100100 : CornerCheck form profiles criticalQ box_0110100100 :=
  cornerCheck_leaf box_0110100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt28 pt17 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0110100101 : RayRectangle := box_011010010.half false true

private def box_01101001010 : RayRectangle := box_0110100101.half true false

private def pw112 := cornerPower qLo qHi (1875649/4194304:ℚ) (2792816461983,2792816462010) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2449727/4194304:ℚ) (4264266569913,4264266569940) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (2056511/4194304:ℚ) (3231531187752,3231531187780) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2006721/4194304:ℚ) (3108407479828,3108407479855) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (31109991/67108864:ℚ) (2956737145740,2956737145767) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (38096025/67108864:ℚ) (4076217655386,4076217655414) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (35998873/67108864:ℚ) (3726335345039,3726335345066) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (29012839/67108864:ℚ) (2647116450189,2647116450216) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw72,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap12Cap : ℚ := pw120.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001010 : CornerCheck form profiles criticalQ box_01101001010 :=
  cornerCheck_leaf box_01101001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt30 pt20 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_01101001011 : RayRectangle := box_0110100101.half true true

private def pw121 := cornerPower qLo qHi (15888851/33554432:ℚ) (3057948708811,3057948708838) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (19762733/33554432:ℚ) (4321281348723,4321281348750) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (17665581/33554432:ℚ) (3617384153442,3617384153469) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (13791699/33554432:ℚ) (2443402800468,2443402800494) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw125.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw125 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001011 : CornerCheck form profiles criticalQ box_01101001011 :=
  cornerCheck_leaf box_01101001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt29 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_0110100101 : CornerCheck form profiles criticalQ box_0110100101 :=
  cornerCheck_split box_0110100101 true check_01101001010 check_01101001011

private theorem check_011010010 : CornerCheck form profiles criticalQ box_011010010 :=
  cornerCheck_split box_011010010 false check_0110100100 check_0110100101

private def box_011010011 : RayRectangle := box_01101001.half true true

private def box_0110100110 : RayRectangle := box_011010011.half false false

private def pw126 := cornerPower qLo qHi (32013517/67108864:ℚ) (3093993187665,3093993187692) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (43483955/67108864:ℚ) (5027041495517,5027041495544) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (30901043/67108864:ℚ) (2925323722476,2925323722503) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (27819213/67108864:ℚ) (2476593853206,2476593853232) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw126,pw127,pw128,pw129]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw73.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100110 : CornerCheck form profiles criticalQ box_0110100110 :=
  cornerCheck_leaf box_0110100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt27 pt29 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_0110100111 : RayRectangle := box_011010011.half false true

private def box_01101001110 : RayRectangle := box_0110100111.half false false

private def pw130 := cornerPower qLo qHi (62455797/134217728:ℚ) (2974518062787,2974518062814) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (80150539/134217728:ℚ) (4416939500384,4416939500412) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (67567627/134217728:ℚ) (3369522025732,3369522025759) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (58261493/134217728:ℚ) (2664187446323,2664187446350) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (65126641/134217728:ℚ) (3178634692463,3178634692491) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (85868303/134217728:ℚ) (4926672851174,4926672851201) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (64896783/134217728:ℚ) (3160871877619,3160871877647) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (52543729/134217728:ℚ) (2261841775746,2261841775772) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw72,pw38,![pw134,pw135,pw136,pw137]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw125.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw125 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001110 : CornerCheck form profiles criticalQ box_01101001110 :=
  cornerCheck_leaf box_01101001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_01101001111 : RayRectangle := box_0110100111.half false true

private def pw138 := cornerPower qLo qHi (8278281/16777216:ℚ) (3264116336617,3264116336645) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (10596087/16777216:ℚ) (4827053261404,4827053261431) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8498935/16777216:ℚ) (3403084910722,3403084910750) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (6181129/16777216:ℚ) (2054365444133,2054365444158) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw138,pw139,pw140,pw141]⟩

private def gap16Cap : ℚ := pw120.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001111 : CornerCheck form profiles criticalQ box_01101001111 :=
  cornerCheck_leaf box_01101001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_0110100111 : CornerCheck form profiles criticalQ box_0110100111 :=
  cornerCheck_split box_0110100111 false check_01101001110 check_01101001111

private theorem check_011010011 : CornerCheck form profiles criticalQ box_011010011 :=
  cornerCheck_split box_011010011 false check_0110100110 check_0110100111

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_split box_01101001 true check_011010010 check_011010011

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 false check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def pw142 := cornerPower qLo qHi (7846385/16777216:ℚ) (2998352434428,2998352434455) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (13125135/16777216:ℚ) (6776687402645,6776687402666) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4736527/16777216:ℚ) (1347236030838,1347236030859) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw142,pw143,pw144,pw142]⟩

private def pw145 := cornerPower qLo qHi (16792377/33554432:ℚ) (3338108850881,3338108850909) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (25150663/33554432:ℚ) (6332307205078,6332307205100) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (12567751/33554432:ℚ) (2108752738696,2108752738721) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (12598073/33554432:ℚ) (2116822323369,2116822323394) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw145,pw146,pw147,pw148]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_leaf box_01101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt37 pt27 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_01101011 : RayRectangle := box_0110101.half false true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw149 := cornerPower qLo qHi (34684361/67108864:ℚ) (3512986967836,3512986967864) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (49201719/67108864:ℚ) (6114313062938,6114313062961) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (28230199/67108864:ℚ) (2534834299974,2534834300000) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (22101449/67108864:ℚ) (1719803591854,1719803591877) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw149,pw150,pw151,pw152]⟩

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt38 pt33 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def box_0110101110 : RayRectangle := box_011010111.half true false

private def box_01101011100 : RayRectangle := box_0110101110.half false false

private def pw153 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33348939/67108864:ℚ) (3301036078646,3301036078674) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (46342837/67108864:ℚ) (5560865052590,5560865052615) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (29565621/67108864:ℚ) (2727499199087,2727499199114) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (24960331/67108864:ℚ) (2085507591287,2085507591312) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw55,pw153,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (67797485/134217728:ℚ) (3387708141412,3387708141439) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (91586067/134217728:ℚ) (5456663512282,5456663512308) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (62225939/134217728:ℚ) (2957185830779,2957185830807) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (46825965/134217728:ℚ) (1884343013083,1884343013107) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw72,pw153,![pw158,pw159,pw160,pw161]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011100 : CornerCheck form profiles criticalQ box_01101011100 :=
  cornerCheck_leaf box_01101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt40 pt35 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_01101011101 : RayRectangle := box_0110101110.half false true

private def pw162 := cornerPower qLo qHi (17224273/33554432:ℚ) (3475206444568,3475206444596) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (22621615/33554432:ℚ) (5353191250505,5353191250530) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (16330159/33554432:ℚ) (3193654678029,3193654678057) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (10932817/33554432:ℚ) (1690810862838,1690810862861) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw153,![pw162,pw163,pw164,pw165]⟩

private theorem check_01101011101 : CornerCheck form profiles criticalQ box_01101011101 :=
  cornerCheck_leaf box_01101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt41 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_0110101110 : CornerCheck form profiles criticalQ box_0110101110 :=
  cornerCheck_split box_0110101110 false check_01101011100 check_01101011101

private def box_0110101111 : RayRectangle := box_011010111.half true true

private def pw166 := cornerPower qLo qHi (1118249/2097152:ℚ) (3691138887632,3691138887660) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1503191/2097152:ℚ) (5899150441532,5899150441556) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (978903/2097152:ℚ) (2989175147024,2989175147052) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (593961/2097152:ℚ) (1354077300750,1354077300771) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw170.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw170 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101111 : CornerCheck form profiles criticalQ box_0110101111 :=
  cornerCheck_leaf box_0110101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_split box_011010111 true check_0110101110 check_0110101111

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw171 := cornerPower qLo qHi (19463221/33554432:ℚ) (4217942095300,4217942095327) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (30868427/33554432:ℚ) (8761294156206,8761294156216) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (9896907/33554432:ℚ) (1444019295000,1444019295022) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (6880309/33554432:ℚ) (811560342155,811560342172) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw171,pw172,pw173,pw174]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt25 pt38 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def box_01101110 : RayRectangle := box_0110111.half true false

private def box_011011100 : RayRectangle := box_01101110.half false false

private def pw175 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (18127799/33554432:ℚ) (3768542318691,3768542318719) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (28009545/33554432:ℚ) (7510510523802,7510510523819) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (11232329/33554432:ℚ) (1764813845518,1764813845541) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (9739191/33554432:ℚ) (1407716941030,1407716941052) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw38,pw175,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (37355205/67108864:ℚ) (3951299516015,3951299516043) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (54919483/67108864:ℚ) (7278192716052,7278192716071) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (25559355/67108864:ℚ) (2165390241278,2165390241304) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (16383685/67108864:ℚ) (1070087303734,1070087303753) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw55,pw175,![pw180,pw181,pw182,pw183]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011100 : CornerCheck form profiles criticalQ box_011011100 :=
  cornerCheck_leaf box_011011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt45 pt39 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_011011101 : RayRectangle := box_01101110.half false true

private def pw184 := cornerPower qLo qHi (9613703/16777216:ℚ) (4137231233827,4137231233855) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (13454969/16777216:ℚ) (7048580119658,7048580119677) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (7163513/16777216:ℚ) (2595419833216,2595419833242) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (3322247/16777216:ℚ) (767918141584,767918141601) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw175,![pw184,pw185,pw186,pw187]⟩

private theorem check_011011101 : CornerCheck form profiles criticalQ box_011011101 :=
  cornerCheck_leaf box_011011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt46 pt43 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_01101110 : CornerCheck form profiles criticalQ box_01101110 :=
  cornerCheck_split box_01101110 false check_011011100 check_011011101

private def box_01101111 : RayRectangle := box_0110111.half true true

private def pw188 := cornerPower qLo qHi (5140707/8388608:ℚ) (4601831394052,4601831394079) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (7442205/8388608:ℚ) (8271809787856,8271809787869) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (3247901/8388608:ℚ) (2222579846447,2222579846473) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (946403/8388608:ℚ) (314823885458,314823885468) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap22Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw192.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw192 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101111 : CornerCheck form profiles criticalQ box_01101111 :=
  cornerCheck_leaf box_01101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt44 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_split box_0110111 true check_01101110 check_01101111

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw193 := cornerPower qLo qHi (11852651/16777216:ℚ) (5765303654696,5765303654720) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (21701781/16777216:ℚ) (15036956566190,15036956566234) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (730261/16777216:ℚ) (69579741499,69579741505) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw193,pw194,pw195,pw195]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt24 pt25 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def box_0111100 : RayRectangle := box_011110.half false false

private def pw196 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (10517229/16777216:ℚ) (4770239441704,4770239441731) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (18842899/16777216:ℚ) (12020601794512,12020601794530) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2065683/16777216:ℚ) (361600483005,361600483017) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2128621/16777216:ℚ) (379217578134,379217578145) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw196,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (22134065/33554432:ℚ) (5171483809549,5171483809575) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (36586191/33554432:ℚ) (11469454709393,11469454709406) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (7226063/33554432:ℚ) (877143585542,877143585559) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1162545/33554432:ℚ) (48463600182,48463600186) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw38,pw196,![pw201,pw202,pw203,pw204]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111100 : CornerCheck form profiles criticalQ box_0111100 :=
  cornerCheck_leaf box_0111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt50 pt44 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_0111101 : RayRectangle := box_011110.half false true

private def pw205 := cornerPower qLo qHi (2904209/4194304:ℚ) (5584563151372,5584563151397) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4435823/4194304:ℚ) (10927913779275,10927913779285) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1290095/4194304:ℚ) (1543258345397,1543258345420) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (241519/4194304:ℚ) (108419737832,108419737838) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw196,![pw205,pw206,pw207,pw208]⟩

private theorem check_0111101 : CornerCheck form profiles criticalQ box_0111101 :=
  cornerCheck_leaf box_0111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt51 pt48 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_split box_011110 false check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half true true

private def pw209 := cornerPower qLo qHi (6476129/8388608:ℚ) (6635761605378,6635761605399) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (10301087/8388608:ℚ) (13847386232193,13847386232226) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1912479/8388608:ℚ) (960077553587,960077553606) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw209,pw210,pw211,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw212.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt49 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 true check_011110 check_011111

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

private def pw213 := cornerPower qLo qHi (34907/131072:ℚ) (1228244045981,1228244046001) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (161701/131072:ℚ) (13949318334565,13949318334599) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (100443/131072:ℚ) (6558337877395,6558337877417) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw213,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (1784735/4194304:ℚ) (2581322966782,2581322966808) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (312417/4194304:ℚ) (163034974582,163034974590) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (4506721/4194304:ℚ) (11206036883792,11206036883804) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw216,pw217,pw218,pw216]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw219 := cornerPower qLo qHi (6039333/16777216:ℚ) (1980172990684,1980172990708) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2349275/16777216:ℚ) (443385151394,443385151406) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (14932187/16777216:ℚ) (8313932287724,8313932287737) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (10233637/16777216:ℚ) (4567984043904,4567984043931) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (7374755/16777216:ℚ) (2717767446798,2717767446825) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (5208157/16777216:ℚ) (1565965763930,1565965763952) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (13596765/16777216:ℚ) (7166676490726,7166676490745) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw223,pw224,pw225,pw223]⟩

private def gap25Cap : ℚ := pw38.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt11 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw226 := cornerPower qLo qHi (13649903/33554432:ℚ) (2403706459719,2403706459745) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (11515921/33554432:ℚ) (1835955883816,1835955883840) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (24098833/33554432:ℚ) (5917734705966,5917734705990) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (17844207/33554432:ℚ) (3675528980993,3675528981021) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (14985325/33554432:ℚ) (2786957996449,2786957996476) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (14374803/33554432:ℚ) (2609151163887,2609151163913) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (22763411/33554432:ℚ) (5406471580786,5406471580811) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw230,pw231,pw232,pw230]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt15 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw233 := cornerPower qLo qHi (28871043/67108864:ℚ) (2626640497438,2626640497465) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (29849213/67108864:ℚ) (2769081228274,2769081228301) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (42432125/67108864:ℚ) (4835680217547,4835680217574) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (33065347/67108864:ℚ) (3256654942302,3256654942329) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (30206465/67108864:ℚ) (2821793483819,2821793483846) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (32708095/67108864:ℚ) (3201062510491,3201062510518) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (41096703/67108864:ℚ) (4596697569978,4596697570005) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw237,pw238,pw239,pw237]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt19 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def pw240 := cornerPower qLo qHi (31541887/67108864:ℚ) (3022060356327,3022060356354) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (35566977/67108864:ℚ) (3655726026744,3655726026772) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (39761281/67108864:ℚ) (4362215191548,4362215191575) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (27347583/67108864:ℚ) (2410377321280,2410377321306) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw240,pw241,pw242,pw243]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_leaf box_1001010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pw244 := cornerPower qLo qHi (16320747/33554432:ℚ) (3190737753254,3190737753281) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (17233685/33554432:ℚ) (3478216746228,3478216746255) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (21427989/33554432:ℚ) (4912462723241,4912462723267) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (12126443/33554432:ℚ) (1992601639048,1992601639072) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw244,pw245,pw246,pw247]⟩

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_leaf box_100101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw248 := cornerPower qLo qHi (4021233/8388608:ℚ) (3117976767142,3117976767170) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (3318799/8388608:ℚ) (2299966000200,2299966000226) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (6464527/8388608:ℚ) (6616929474712,6616929474734) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (2972657/8388608:ℚ) (1931536470884,1931536470908) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw248,pw249,pw250,pw251]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt57 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw252 := cornerPower qLo qHi (8710177/16777216:ℚ) (3538118746969,3538118746996) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (8067039/16777216:ℚ) (3133089694095,3133089694122) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (12261343/16777216:ℚ) (6083546999158,6083546999182) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (4515873/16777216:ℚ) (1249125184361,1249125184381) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw252,pw253,pw254,pw255]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw256 := cornerPower qLo qHi (4237181/8388608:ℚ) (3387503101411,3387503101438) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (2054275/8388608:ℚ) (1075321358605,1075321358624) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (8345731/8388608:ℚ) (9919108427360,9919108427364) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2140029/8388608:ℚ) (1147331491706,1147331491726) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw256,pw257,pw258,pw259]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt55 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def pw260 := cornerPower qLo qHi (1226223/2097152:ℚ) (4271770621254,4271770621282) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (870929/2097152:ℚ) (2483725335907,2483725335933) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1919505/2097152:ℚ) (8691064909148,8691064909159) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (177647/2097152:ℚ) (199896887749,199896887758) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw260,pw261,pw262,pw263]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw264 := cornerPower qLo qHi (3333655/8388608:ℚ) (2316305141179,2316305141205) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13443561/8388608:ℚ) (21117331030055,21117331030165) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw264,pw264,pw265,pw264]⟩

private def pw266 := cornerPower qLo qHi (4669077/8388608:ℚ) (3950865474706,3950865474733) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (474773/8388608:ℚ) (105494206022,105494206029) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (12108139/8388608:ℚ) (17890530014777,17890530014850) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw266,pw267,pw268,pw267]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw269 := cornerPower qLo qHi (1334197/2097152:ℚ) (4883122235882,4883122235909) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (238667/2097152:ℚ) (319192663381,319192663391) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2860107/2097152:ℚ) (16352247675382,16352247675439) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw269,pw270,pw271,pw270]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt66 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw272 := cornerPower qLo qHi (6004499/8388608:ℚ) (5886303418819,5886303418843) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2384109/8388608:ℚ) (1361550883237,1361550883259) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (10772717/8388608:ℚ) (14865617611111,14865617611153) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw272,pw273,pw274,pw273]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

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

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def pw275 := cornerPower qLo qHi (16104799/33554432:ℚ) (3124082836932,3124082836960) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (18498209/33554432:ℚ) (3891317487819,3891317487846) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (19546785/33554432:ℚ) (4246680907249,4246680907277) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (12959071/33554432:ℚ) (2213764905846,2213764905872) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw275,pw276,pw277,pw278]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt31 pt62 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw279 := cornerPower qLo qHi (32877309/67108864:ℚ) (3227350076170,3227350076198) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (38425859/67108864:ℚ) (4132295224101,4132295224129) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (24488701/67108864:ℚ) (2023396563202,2023396563226) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw279,pw280,pw280,pw281]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw282 := cornerPower qLo qHi (8494229/16777216:ℚ) (3400098779790,3400098779818) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (9331563/16777216:ℚ) (3946446598438,3946446598466) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (10380139/16777216:ℚ) (4672064258195,4672064258222) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (5348501/16777216:ℚ) (1633373223655,1633373223678) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw282,pw283,pw284,pw285]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt73 pt63 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw286 := cornerPower qLo qHi (64655011/134217728:ℚ) (3142228053661,3142228053689) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (77951325/134217728:ℚ) (4226398416540,4226398416568) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (73757021/134217728:ℚ) (3871679715470,3871679715498) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (52072099/134217728:ℚ) (2229748158544,2229748158569) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (67325855/134217728:ℚ) (3350432301813,3350432301840) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (83669089/134217728:ℚ) (4728186743932,4728186743958) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (71086177/134217728:ℚ) (3651835134284,3651835134312) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (46354335/134217728:ℚ) (1854350656944,1854350656968) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw72,pw38,![pw290,pw291,pw292,pw293]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt36 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw294 := cornerPower qLo qHi (34212731/67108864:ℚ) (3437576904868,3437576904896) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (41284741/67108864:ℚ) (4630077390920,4630077390947) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (37090437/67108864:ℚ) (3907002836510,3907002836538) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (21629819/67108864:ℚ) (1662000465959,1662000465982) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw294,pw295,pw296,pw297]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw298 := cornerPower qLo qHi (17656169/33554432:ℚ) (3614329936162,3614329936190) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (20092567/33554432:ℚ) (4436146933540,4436146933567) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (9267561/33554432:ℚ) (1301210680226,1301210680247) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw298,pw299,pw299,pw300]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw301 := cornerPower qLo qHi (18088065/33554432:ℚ) (3755458605809,3755458605836) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (17563519/33554432:ℚ) (3584315638342,3584315638370) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (23854975/33554432:ℚ) (5823105236364,5823105236389) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (7602305/33554432:ℚ) (950624241754,950624241772) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw301,pw302,pw303,pw304]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt74 pt65 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw305 := cornerPower qLo qHi (293059/524288:ℚ) (3977543416529,3977543416557) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (296765/524288:ℚ) (4057560891654,4057560891682) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (362301/524288:ℚ) (5566893445085,5566893445110) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (96451/524288:ℚ) (683337771469,683337771484) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw305,pw306,pw307,pw308]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def box_11000010000 : RayRectangle := box_1100001000.half false false

private def pw309 := cornerPower qLo qHi (69996699/134217728:ℚ) (3563525488952,3563525488980) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (89386853/134217728:ℚ) (5250451932589,5250451932615) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (68415333/134217728:ℚ) (3436770410306,3436770410334) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (40636571/134217728:ℚ) (1505131082502,1505131082524) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw72,pw153,![pw309,pw310,pw311,pw312]⟩

private theorem check_11000010000 : CornerCheck form profiles criticalQ box_11000010000 :=
  cornerCheck_leaf box_11000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt42 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11000010001 : RayRectangle := box_1100001000.half false true

private def pw313 := cornerPower qLo qHi (35548153/67108864:ℚ) (3652659898225,3652659898253) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (44143623/67108864:ℚ) (5148449287444,5148449287470) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (35755015/67108864:ℚ) (3686406485370,3686406485398) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (18770937/67108864:ℚ) (1327546863217,1327546863238) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw55,pw153,![pw313,pw314,pw315,pw316]⟩

private theorem check_11000010001 : CornerCheck form profiles criticalQ box_11000010001 :=
  cornerCheck_leaf box_11000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_split box_1100001000 false check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw317 := cornerPower qLo qHi (36883575/67108864:ℚ) (3872522466053,3872522466081) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (47002505/67108864:ℚ) (5686846031214,5686846031239) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (34419593/67108864:ℚ) (3470578208631,3470578208659) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (15912055/67108864:ℚ) (1021676626044,1021676626062) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw317,pw318,pw319,pw320]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt43 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw321 := cornerPower qLo qHi (2290485/4194304:ℚ) (3833353892783,3833353892810) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (2690251/4194304:ℚ) (4946669260526,4946669260552) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2428107/4194304:ℚ) (4204771980183,4204771980211) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (979765/4194304:ℚ) (997782720162,997782720181) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw38,pw153,![pw321,pw322,pw323,pw324]⟩

private theorem check_1100001010 : CornerCheck form profiles criticalQ box_1100001010 :=
  cornerCheck_leaf box_1100001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt82 pt78 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw325 := cornerPower qLo qHi (18991591/33554432:ℚ) (4057097353298,4057097353326) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (22951449/33554432:ℚ) (5477427400142,5477427400167) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (18757145/33554432:ℚ) (3978003579430,3978003579458) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (6408679/33554432:ℚ) (725172766108,725172766124) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw325,pw326,pw327,pw328]⟩

private theorem check_1100001011 : CornerCheck form profiles criticalQ box_1100001011 :=
  cornerCheck_leaf box_1100001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw329 := cornerPower qLo qHi (10045599/16777216:ℚ) (4435667879748,4435667879775) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (10925921/16777216:ℚ) (5067362444284,5067362444311) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1656991/16777216:ℚ) (254964140772,254964140781) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw329,pw330,pw330,pw331]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt85 pt80 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def box_110001000 : RayRectangle := box_11000100.half false false

private def pw332 := cornerPower qLo qHi (39554419/67108864:ℚ) (4326299469768,4326299469795) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (52720269/67108864:ℚ) (6821695540676,6821695540697) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31748749/67108864:ℚ) (3053533975144,3053533975171) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (10194291/67108864:ℚ) (504464321561,504464321574) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw55,pw175,![pw332,pw333,pw334,pw335]⟩

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_leaf box_110001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt47 pt83 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110001001 : RayRectangle := box_11000100.half false true

private def pw336 := cornerPower qLo qHi (20327013/33554432:ℚ) (4518467729295,4518467729322) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (25810331/33554432:ℚ) (6597562454328,6597562454350) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (17421723/33554432:ℚ) (3538559451839,3538559451867) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3549797/33554432:ℚ) (284312255172,284312255181) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw38,pw175,![pw336,pw337,pw338,pw339]⟩

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_leaf box_110001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt87 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw340 := cornerPower qLo qHi (21662435/33554432:ℚ) (4997923165682,4997923165708) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (28669213/33554432:ℚ) (7792790156534,7792790156550) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (16086301/33554432:ℚ) (3118397384214,3118397384242) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (690915/33554432:ℚ) (21244067996,21244068000) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw340,pw341,pw342,pw343]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw344 := cornerPower qLo qHi (11381021/16777216:ℚ) (5405956243715,5405956243740) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (13784803/16777216:ℚ) (7324400071525,7324400071543) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (9590499/16777216:ℚ) (4121415325337,4121415325364) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1201891/16777216:ℚ) (153266786893,153266786901) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw344,pw345,pw346,pw347]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt89 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw348 := cornerPower qLo qHi (10477495/16777216:ℚ) (4741706948722,4741706948748) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (8396873/16777216:ℚ) (3338540192251,3338540192279) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (14688329/16777216:ℚ) (8099764111214,8099764111228) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (8265/16777216:ℚ) (57249660,57249663) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw348,pw349,pw350,pw351]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt80 pt67 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw352 := cornerPower qLo qHi (5572603/8388608:ℚ) (5229501171588,5229501171614) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (4913157/8388608:ℚ) (4283185052137,4283185052165) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (7010309/8388608:ℚ) (7523983452520,7523983452538) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (718853/8388608:ℚ) (203594510304,203594510313) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw352,pw353,pw354,pw355]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt86 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw356 := cornerPower qLo qHi (5356655/8388608:ℚ) (4911965293008,4911965293035) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (6177681/8388608:ℚ) (6157648214105,6157648214128) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (5129105/8388608:ℚ) (4585381131162,4585381131189) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (113775/8388608:ℚ) (10961141679,10961141683) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw175,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (11812917/16777216:ℚ) (5734700814213,5734700814237) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (11255755/16777216:ℚ) (5311953394770,5311953394795) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (13352907/16777216:ℚ) (6964025684638,6964025684658) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (2867147/16777216:ℚ) (608003282022,608003282037) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw3,pw175,![pw360,pw361,pw362,pw363]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw364 := cornerPower qLo qHi (3120157/4194304:ℚ) (6256890266064,6256890266086) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3171299/4194304:ℚ) (6420214698553,6420214698576) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (1074147/4194304:ℚ) (1154362557175,1154362557194) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw364,pw365,pw365,pw366]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt90 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw367 := cornerPower qLo qHi (24333279/33554432:ℚ) (6009241562538,6009241562561) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (34386977/33554432:ℚ) (10396101470310,10396101470316) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (13415457/33554432:ℚ) (2338600425688,2338600425714) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (5026849/33554432:ℚ) (493481918316,493481918329) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw38,pw196,![pw367,pw368,pw369,pw370]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt52 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw371 := cornerPower qLo qHi (12716443/16777216:ℚ) (6445298442608,6445298442630) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (16643685/16777216:ℚ) (9874145741609,9874145741613) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (8255077/16777216:ℚ) (3249626917202,3249626917230) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (4060773/16777216:ℚ) (1055569610341,1055569610360) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw196,![pw371,pw372,pw373,pw374]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt96 pt90 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw375 := cornerPower qLo qHi (27004123/33554432:ℚ) (7087721290836,7087721290855) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (40104741/33554432:ℚ) (13266266807709,13266266807737) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (10744613/33554432:ℚ) (1644910792302,1644910792325) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw375,pw376,pw377,pw377]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw378 := cornerPower qLo qHi (14051865/16777216:ℚ) (7550577895825,7550577895842) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (19502567/16777216:ℚ) (12694394264612,12694394264636) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (6919655/16777216:ℚ) (2456785436420,2456785436446) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw378,pw379,pw380,pw380]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw381 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (3012183/4194304:ℚ) (5917201893101,5917201893124) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (3803561/4194304:ℚ) (8564211915869,8564211915881) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (2230697/4194304:ℚ) (3675975926714,3675975926741) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (657833/4194304:ℚ) (530673664590,530673664603) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw13,pw381,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (23861649/33554432:ℚ) (5825687594080,5825687594104) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (26469999/33554432:ℚ) (6866813543677,6866813543698) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (22275695/33554432:ℚ) (5224029795488,5224029795514) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (5498479/33554432:ℚ) (568853392379,568853392393) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw175,pw3,![pw386,pw387,pw388,pw389]⟩

private def pw390 := cornerPower qLo qHi (25197071/33554432:ℚ) (6350836489247,6350836489269) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (29328881/33554432:ℚ) (8078895133712,8078895133726) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (20940273/33554432:ℚ) (4736429836798,4736429836825) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (8357361/33554432:ℚ) (1104558396481,1104558396500) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw175,pw381,![pw390,pw391,pw392,pw393]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_leaf box_11011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def pw394 := cornerPower qLo qHi (26532493/33554432:ℚ) (6892526874460,6892526874481) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (32187763/33554432:ℚ) (9362180479598,9362180479605) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (19604851/33554432:ℚ) (4266692986442,4266692986469) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (11216243/33554432:ℚ) (1760809660312,1760809660336) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw175,pw196,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw398.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw398 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_leaf box_11011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt97 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def pw399 := cornerPower qLo qHi (13148339/16777216:ℚ) (6795685931544,6795685931565) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (14114637/16777216:ℚ) (7604107975995,7604107976012) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (12017485/16777216:ℚ) (5892898176123,5892898176147) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (5726029/16777216:ℚ) (1819844741445,1819844741469) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw3,pw381,![pw399,pw400,pw401,pw402]⟩

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_leaf box_11011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt95 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half true true

private def pw403 := cornerPower qLo qHi (6908025/8388608:ℚ) (7350732236038,7350732236056) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (7772039/8388608:ℚ) (8860345982595,8860345982606) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (5674887/8388608:ℚ) (5382450737888,5382450737913) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (3577735/8388608:ℚ) (2590802662183,2590802662210) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw196,![pw403,pw404,pw405,pw406]⟩

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_leaf box_11011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def box_11011100 : RayRectangle := box_1101110.half true false

private def pw407 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (6692077/8388608:ℚ) (6989872611048,6989872611068) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (9036563/8388608:ℚ) (11251631396879,11251631396891) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (3793683/8388608:ℚ) (2842995533096,2842995533123) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2745107/8388608:ℚ) (1702496212969,1702496212992) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw13,pw407,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (27867915/33554432:ℚ) (7450407761166,7450407761183) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (35046645/33554432:ℚ) (10713967770876,10713967770883) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (18269429/33554432:ℚ) (3815315055212,3815315055239) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (14075125/33554432:ℚ) (2523465682892,2523465682918) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw175,pw407,![pw412,pw413,pw414,pw415]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw212.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011100 : CornerCheck form profiles criticalQ box_11011100 :=
  cornerCheck_leaf box_11011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt106 pt103 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11011101 : RayRectangle := box_1101110.half true true

private def pw416 := cornerPower qLo qHi (29203337/33554432:ℚ) (8024152329837,8024152329852) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (37905527/33554432:ℚ) (12131875936337,12131875936356) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (16934007/33554432:ℚ) (3382842192120,3382842192148) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw175,pw0,![pw416,pw417,pw418,pw418]⟩

private def pw419 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw419.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw419 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011101 : CornerCheck form profiles criticalQ box_11011101 :=
  cornerCheck_leaf box_11011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt99 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_split box_1101110 true check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw420 := cornerPower qLo qHi (14483761/16777216:ℚ) (7921698302264,7921698302279) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (16973519/16777216:ℚ) (10186083278378,10186083278382) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (10682063/16777216:ℚ) (4889277714416,4889277714443) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (8584911/16777216:ℚ) (3457809914126,3457809914154) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw3,pw407,![pw420,pw421,pw422,pw423]⟩

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_leaf box_11011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt107 pt105 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw424 := cornerPower qLo qHi (946967/1048576:ℚ) (8508275158249,8508275158261) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (1150185/1048576:ℚ) (11578823527030,11578823527045) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (625897/1048576:ℚ) (4413819710846,4413819710874) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw424,pw425,pw426,pw426]⟩

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_leaf box_11011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt108 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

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

private def pw427 := cornerPower qLo qHi (10909391/16777216:ℚ) (5055216717722,5055216717748) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (5867825/16777216:ℚ) (1891787542973,1891787542997) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (18450737/16777216:ℚ) (11626504394592,11626504394607) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (1673521/16777216:ℚ) (259007239877,259007239887) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw196,pw15,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (5788551/8388608:ℚ) (5554318558929,5554318558954) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (3648633/8388608:ℚ) (2672645787494,2672645787521) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (8891513/8388608:ℚ) (10966726010570,10966726010580) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1551481/8388608:ℚ) (689147419489,689147419505) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw196,pw38,![pw431,pw432,pw433,pw434]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt91 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw435 := cornerPower qLo qHi (12244813/16777216:ℚ) (6070553103930,6070553103954) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (8726707/16777216:ℚ) (3548766996037,3548766996065) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (17115315/16777216:ℚ) (10321283353563,10321283353568) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (4532403/16777216:ℚ) (1256379902836,1256379902857) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw196,pw13,![pw435,pw436,pw437,pw438]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt92 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def pw439 := cornerPower qLo qHi (12676709/16777216:ℚ) (6413407936600,6413407936622) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (6197659/16777216:ℚ) (2063079918050,2063079918075) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (20877723/16777216:ℚ) (14142075999671,14142075999707) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw439,pw440,pw441,pw440]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt112 pt71 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw442 := cornerPower qLo qHi (3336105/4194304:ℚ) (6957011503385,6957011503405) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (1906775/4194304:ℚ) (2866629174140,2866629174167) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (5052503/4194304:ℚ) (13431946363076,13431946363106) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw442,pw443,pw444,pw443]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw445 := cornerPower qLo qHi (3228131/4194304:ℚ) (6603525946230,6603525946252) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (2539037/4194304:ℚ) (4513283742146,4513283742173) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (4111901/4194304:ℚ) (9690406027247,9690406027252) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1490461/4194304:ℚ) (1940055161571,1940055161595) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw196,pw175,![pw445,pw446,pw447,pw448]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt94 pt113 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw449 := cornerPower qLo qHi (24725441/33554432:ℚ) (6163461789698,6163461789721) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (21411903/33554432:ℚ) (4906619001441,4906619001468) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (29800511/33554432:ℚ) (8285771190042,8285771190055) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (8828991/33554432:ℚ) (1204972728367,1204972728388) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw381,pw175,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (26060863/33554432:ℚ) (6699351656193,6699351656214) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (24270785/33554432:ℚ) (5984798823250,5984798823274) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (28465089/33554432:ℚ) (7705032698711,7705032698727) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (11687873/33554432:ℚ) (1879595250927,1879595250951) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw381,pw3,![pw453,pw454,pw455,pw456]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw457 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (12399/16384:ℚ) (6429345892085,6429345892107) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (11153/16384:ℚ) (5435838029106,5435838029131) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (14225/16384:ℚ) (7993455350514,7993455350529) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (5009/16384:ℚ) (1528512804331,1528512804353) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw381,pw457,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (26492759/33554432:ℚ) (6876174102404,6876174102424) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (21741737/33554432:ℚ) (5026953360987,5026953361013) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (32227497/33554432:ℚ) (9380504646583,9380504646590) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (13353129/33554432:ℚ) (2321403064720,2321403064746) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw196,pw457,![pw462,pw463,pw464,pw465]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw192.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw192 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010110 : CornerCheck form profiles criticalQ box_111010110 :=
  cornerCheck_leaf box_111010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt119 pt116 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def pw466 := cornerPower qLo qHi (13580235/16777216:ℚ) (7152872025885,7152872025904) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (11585589/16777216:ℚ) (5560773573363,5560773573387) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (15779893/16777216:ℚ) (9074336680801,9074336680809) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (7391285/16777216:ℚ) (2727428869248,2727428869274) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw196,pw3,![pw466,pw467,pw468,pw469]⟩

private def pw470 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw470.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw470 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010111 : CornerCheck form profiles criticalQ box_111010111 :=
  cornerCheck_leaf box_111010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt118 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw471 := cornerPower qLo qHi (25589233/33554432:ℚ) (6508210723938,6508210723960) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (16353807/33554432:ℚ) (3200987899792,3200987899820) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (37325327/33554432:ℚ) (11838874776329,11838874776346) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (12159503/33554432:ℚ) (2001218615880,2001218615905) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw407,pw13,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (26924655/33554432:ℚ) (7054690900139,7054690900158) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (19212689/33554432:ℚ) (4132213239888,4132213239916) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (35989905/33554432:ℚ) (11174592391821,11174592391833) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (15018385/33554432:ℚ) (2796709378112,2796709378139) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw407,pw175,![pw475,pw476,pw477,pw478]⟩

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_leaf box_11101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt116 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw479 := cornerPower qLo qHi (14012131/16777216:ℚ) (7516766115835,7516766115852) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (9056541/16777216:ℚ) (3763694309285,3763694309313) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (19542301/16777216:ℚ) (12735410908888,12735410908912) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw175,![pw479,pw480,pw481,pw480]⟩

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_leaf box_11101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt115 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def box_111011100 : RayRectangle := box_11101110.half true false

private def pw482 := cornerPower qLo qHi (13796183/16777216:ℚ) (7333986075100,7333986075118) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (10321065/16777216:ℚ) (4629991891873,4629991891900) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (17661097/16777216:ℚ) (10847786896799,10847786896808) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (8223913/16777216:ℚ) (3230204444595,3230204444623) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw407,pw457,![pw482,pw483,pw484,pw485]⟩

private theorem check_111011100 : CornerCheck form profiles criticalQ box_111011100 :=
  cornerCheck_leaf box_111011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt120 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111011101 : RayRectangle := box_11101110.half true true

private def pw486 := cornerPower qLo qHi (28260077/33554432:ℚ) (7617263226859,7617263226876) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (22071571/33554432:ℚ) (5148360373239,5148360373265) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (34654483/33554432:ℚ) (10524575396852,10524575396859) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (17877267/33554432:ℚ) (3686327884272,3686327884299) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw407,pw3,![pw486,pw487,pw488,pw489]⟩

private theorem check_111011101 : CornerCheck form profiles criticalQ box_111011101 :=
  cornerCheck_leaf box_111011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt121 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_split box_11101110 true check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half false true

private def box_111011110 : RayRectangle := box_11101111.half true false

private def pw490 := cornerPower qLo qHi (28691973/33554432:ℚ) (7802597904078,7802597904094) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (19542523/33554432:ℚ) (4245213404132,4245213404159) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (38416891/33554432:ℚ) (12392300306835,12392300306855) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw457,![pw490,pw491,pw492,pw491]⟩

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_leaf box_111011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt125 pt124 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111011111 : RayRectangle := box_11101111.half true true

private def pw493 := cornerPower qLo qHi (7339921/8388608:ℚ) (8092347598141,8092347598156) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (5242991/8388608:ℚ) (4747796051561,4747796051588) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (9437295/8388608:ℚ) (12052660571999,12052660572017) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw493,pw494,pw495,pw494]⟩

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_leaf box_111011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt126 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 true check_111011110 check_111011111

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def pw496 := cornerPower qLo qHi (27396285/33554432:ℚ) (7251553068011,7251553068029) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (27129667/33554432:ℚ) (7140018831468,7140018831487) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (14546755/33554432:ℚ) (2658791860789,2658791860816) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw381,pw381,![pw496,pw497,pw497,pw498]⟩

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_leaf box_11110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt104 pt118 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11110001 : RayRectangle := box_1111000.half false true

private def box_111100010 : RayRectangle := box_11110001.half true false

private def pw499 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (13364287/16777216:ℚ) (6973434913293,6973434913313) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (12850113/16777216:ℚ) (6553009814814,6553009814836) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (13898689/16777216:ℚ) (7420540885132,7420540885150) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (6558657/16777216:ℚ) (2256762765823,2256762765849) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw381,pw499,![pw500,pw501,pw502,pw503]⟩

private def pw504 := cornerPower qLo qHi (27828181/33554432:ℚ) (7433578088794,7433578088812) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (24600619/33554432:ℚ) (6114218323627,6114218323651) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (30892075/33554432:ℚ) (8771934715612,8771934715623) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (16212011/33554432:ℚ) (3157110179743,3157110179771) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw196,pw499,![pw504,pw505,pw506,pw507]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100010 : CornerCheck form profiles criticalQ box_111100010 :=
  cornerCheck_leaf box_111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt130 pt121 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111100011 : RayRectangle := box_11110001.half true true

private def pw508 := cornerPower qLo qHi (7123973/8388608:ℚ) (7718252087052,7718252087068) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (6507515/8388608:ℚ) (6686805641204,6686805641226) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (7556091/8388608:ℚ) (8473332327339,8473332327352) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (4410363/8388608:ℚ) (3609556141922,3609556141950) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw196,pw381,![pw508,pw509,pw510,pw511]⟩

private def pw512 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw512.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw512 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100011 : CornerCheck form profiles criticalQ box_111100011 :=
  cornerCheck_leaf box_111100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt129 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_split box_11110001 true check_111100010 check_111100011

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw513 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (26964389/33554432:ℚ) (7071198977560,7071198977580) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (29658715/33554432:ℚ) (8223370846762,8223370846775) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (23367259/33554432:ℚ) (5635541257219,5635541257244) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (12881499/33554432:ℚ) (2192798694413,2192798694438) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw3,pw513,![pw514,pw515,pw516,pw517]⟩

private def pw518 := cornerPower qLo qHi (7015999/8388608:ℚ) (7533665005009,7533665005027) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (7139777/8388608:ℚ) (7745407994508,7745407994525) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (6615489/8388608:ℚ) (6863506805643,6863506805664) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (3994049/8388608:ℚ) (3084635228079,3084635228106) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw381,pw513,![pw518,pw519,pw520,pw521]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw398.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw398 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_leaf box_111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt133 pt129 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw522 := cornerPower qLo qHi (28731707/33554432:ℚ) (7819731003315,7819731003331) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (29988549/33554432:ℚ) (8368789503384,8368789503397) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (25794245/33554432:ℚ) (6591046503292,6591046503314) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (17405637/33554432:ℚ) (3533382368773,3533382368801) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw381,pw196,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw526.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw526 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_leaf box_111100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt105 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw527 := cornerPower qLo qHi (29163603/33554432:ℚ) (8006855159216,8006855159231) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (27459501/33554432:ℚ) (7278091683793,7278091683811) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (29556653/33554432:ℚ) (8178564135443,8178564135457) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (19070893/33554432:ℚ) (4083980926062,4083980926090) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw196,pw513,![pw527,pw528,pw529,pw530]⟩

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt134 pt132 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def pw531 := cornerPower qLo qHi (14915657/16777216:ℚ) (8299349711716,8299349711729) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (14444471/16777216:ℚ) (7887665859084,7887665859100) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (10250167/16777216:ℚ) (4579684195706,4579684195734) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw196,pw196,![pw531,pw532,pw532,pw533]⟩

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_leaf box_111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt135 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def box_11110100 : RayRectangle := box_1111010.half false false

private def box_111101000 : RayRectangle := box_11110100.half true false

private def box_1111010000 : RayRectangle := box_111101000.half false false

private def pw534 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (55420547/67108864:ℚ) (7383720110181,7383720110199) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (45242749/67108864:ℚ) (5353101047320,5353101047345) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (66214269/67108864:ℚ) (9789541810137,9789541810141) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (32659837/67108864:ℚ) (3193580131103,3193580131130) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw534,pw3,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower qLo qHi (56755969/67108864:ℚ) (7667696294595,7667696294611) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (48101631/67108864:ℚ) (5899056946589,5899056946613) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (64878847/67108864:ℚ) (9478462130556,9478462130563) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (35518719/67108864:ℚ) (3647867473803,3647867473830) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw534,pw499,![pw539,pw540,pw541,pw542]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw212.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010000 : CornerCheck form profiles criticalQ box_1111010000 :=
  cornerCheck_leaf box_1111010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt131 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111010001 : RayRectangle := box_111101000.half false true

private def pw543 := cornerPower qLo qHi (7231947/8388608:ℚ) (7904483028652,7904483028667) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (5875253/8388608:ℚ) (5686753792502,5686753792526) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (8496693/8388608:ℚ) (10204986474583,10204986474587) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (4826677/8388608:ℚ) (4164309167042,4164309167069) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw407,pw499,![pw543,pw544,pw545,pw546]⟩

private def pw547 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw547.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw547 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010001 : CornerCheck form profiles criticalQ box_1111010001 :=
  cornerCheck_leaf box_1111010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt126 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111101000 : CornerCheck form profiles criticalQ box_111101000 :=
  cornerCheck_split box_111101000 false check_1111010000 check_1111010001

private def box_111101001 : RayRectangle := box_11110100.half true true

private def box_1111010010 : RayRectangle := box_111101001.half false false

private def pw548 := cornerPower qLo qHi (58091391/67108864:ℚ) (7955608321019,7955608321034) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (50960513/67108864:ℚ) (6464335981833,6464335981855) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (63543425/67108864:ℚ) (9171105722510,9171105722519) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (38377601/67108864:ℚ) (4124072864145,4124072864172) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw534,pw381,![pw548,pw549,pw550,pw551]⟩

private theorem check_1111010010 : CornerCheck form profiles criticalQ box_1111010010 :=
  cornerCheck_leaf box_1111010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt139 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1111010011 : RayRectangle := box_111101001.half false true

private def pw552 := cornerPower qLo qHi (29595499/33554432:ℚ) (8195607447299,8195607447313) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (24930453/33554432:ℚ) (6244656862416,6244656862438) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (33319061/33554432:ℚ) (9889049502807,9889049502811) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (20736149/33554432:ℚ) (4663460538084,4663460538111) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw407,pw381,![pw552,pw553,pw554,pw555]⟩

private theorem check_1111010011 : CornerCheck form profiles criticalQ box_1111010011 :=
  cornerCheck_leaf box_1111010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt141 pt140 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111101001 : CornerCheck form profiles criticalQ box_111101001 :=
  cornerCheck_split box_111101001 false check_1111010010 check_1111010011

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_split box_11110100 true check_111101000 check_111101001

private def box_11110101 : RayRectangle := box_1111010.half false true

private def box_111101010 : RayRectangle := box_11110101.half true false

private def box_1111010100 : RayRectangle := box_111101010.half false false

private def pw556 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (57619761/67108864:ℚ) (7853479487485,7853479487501) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (43043535/67108864:ℚ) (4946581648699,4946581648725) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (72403663/67108864:ℚ) (11279064888099,11279064888111) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (38849231/67108864:ℚ) (4204689468178,4204689468205) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw556,pw3,![pw557,pw558,pw559,pw560]⟩

private def pw561 := cornerPower qLo qHi (58955183/67108864:ℚ) (8143917120962,8143917120977) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (45902417/67108864:ℚ) (5477336429919,5477336429944) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (71068241/67108864:ℚ) (10951124538624,10951124538634) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (41708113/67108864:ℚ) (4705558563058,4705558563085) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw556,pw499,![pw561,pw562,pw563,pw564]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw419.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw419 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010100 : CornerCheck form profiles criticalQ box_1111010100 :=
  cornerCheck_leaf box_1111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt140 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111010101 : RayRectangle := box_111101010.half false true

private def pw565 := cornerPower qLo qHi (30027395/33554432:ℚ) (8385977963425,8385977963438) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (22401405/33554432:ℚ) (5270833355669,5270833355694) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (37081469/33554432:ℚ) (11716517056029,11716517056044) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw0,pw499,![pw565,pw566,pw567,pw566]⟩

private def pw568 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw568.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw568 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010101 : CornerCheck form profiles criticalQ box_1111010101 :=
  cornerCheck_leaf box_1111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt144 pt128 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111101010 : CornerCheck form profiles criticalQ box_111101010 :=
  cornerCheck_split box_111101010 false check_1111010100 check_1111010101

private def box_111101011 : RayRectangle := box_11110101.half true true

private def box_1111010110 : RayRectangle := box_111101011.half false false

private def pw569 := cornerPower qLo qHi (60290605/67108864:ℚ) (8438228974985,8438228974997) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (48761299/67108864:ℚ) (6027793664840,6027793664863) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (69732819/67108864:ℚ) (10626769271712,10626769271719) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (44566995/67108864:ℚ) (5226930287269,5226930287295) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw556,pw381,![pw569,pw570,pw571,pw572]⟩

private theorem check_1111010110 : CornerCheck form profiles criticalQ box_1111010110 :=
  cornerCheck_leaf box_1111010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt142 pt144 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1111010111 : RayRectangle := box_111101011.half false true

private def pw573 := cornerPower qLo qHi (15347553/16777216:ℚ) (8683452944929,8683452944941) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (11915423/16777216:ℚ) (5813772575834,5813772575859) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (18206879/16777216:ℚ) (11383895753255,11383895753268) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw0,pw381,![pw573,pw574,pw575,pw574]⟩

private theorem check_1111010111 : CornerCheck form profiles criticalQ box_1111010111 :=
  cornerCheck_leaf box_1111010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt146 pt145 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111101011 : CornerCheck form profiles criticalQ box_111101011 :=
  cornerCheck_split box_111101011 false check_1111010110 check_1111010111

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_split box_11110101 true check_111101010 check_111101011

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 false check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def box_111101100 : RayRectangle := box_11110110.half true false

private def pw576 := cornerPower qLo qHi (15131605/16777216:ℚ) (8490599672231,8490599672244) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (13179947/16777216:ℚ) (6821596895097,6821596895118) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (16325675/16777216:ℚ) (9576794682588,9576794682594) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (11082795/16777216:ℚ) (5183162897194,5183162897220) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw407,pw513,![pw576,pw577,pw578,pw579]⟩

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_leaf box_111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt136 pt142 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111101101 : RayRectangle := box_11110110.half true true

private def pw580 := cornerPower qLo qHi (30930921/33554432:ℚ) (8789424049893,8789424049903) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (27789335/33554432:ℚ) (7417138119535,7417138119553) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (31983639/33554432:ℚ) (9268253083912,9268253083920) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (23595031/33554432:ℚ) (5722854862657,5722854862681) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw407,pw196,![pw580,pw581,pw582,pw583]⟩

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_leaf box_111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt137 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 true check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half false true

private def box_111101110 : RayRectangle := box_11110111.half true false

private def pw584 := cornerPower qLo qHi (31362817/33554432:ℚ) (8984737604862,8984737604872) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (25260287/33554432:ℚ) (6376108822021,6376108822043) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (35746047/33554432:ℚ) (11054823329004,11054823329014) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw0,pw513,![pw584,pw585,pw586,pw585]⟩

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_leaf box_111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt148 pt147 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111101111 : RayRectangle := box_11110111.half true true

private def pw587 := cornerPower qLo qHi (500477/524288:ℚ) (9289798064821,9289798064829) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (417027/524288:ℚ) (6957378387752,6957378387772) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (548099/524288:ℚ) (10729327149713,10729327149721) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw0,pw196,![pw587,pw588,pw589,pw588]⟩

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 true check_111101110 check_111101111

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def box_11111000 : RayRectangle := box_1111100.half true false

private def box_111110000 : RayRectangle := box_11111000.half false false

private def pw590 := cornerPower qLo qHi (56363807/67108864:ℚ) (7583893510058,7583893510075) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (61076705/67108864:ℚ) (8613273499638,8613273499650) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (48493793/67108864:ℚ) (5975465236939,5975465236962) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (31716577/67108864:ℚ) (3048631172212,3048631172239) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw499,pw196,![pw590,pw591,pw592,pw593]⟩

private def pw594 := cornerPower qLo qHi (59034651/67108864:ℚ) (8161322912657,8161322912671) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (66794469/67108864:ℚ) (9925848685176,9925848685179) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (45822949/67108864:ℚ) (5462314521075,5462314521100) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (37434341/67108864:ℚ) (3964575014764,3964575014791) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw499,pw407,![pw594,pw595,pw596,pw597]⟩

private theorem check_111110000 : CornerCheck form profiles criticalQ box_111110000 :=
  cornerCheck_leaf box_111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt109 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111110001 : RayRectangle := box_11111000.half false true

private def pw598 := cornerPower qLo qHi (30067129/33554432:ℚ) (8403572804960,8403572804973) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (32847431/33554432:ℚ) (9668108195160,9668108195165) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (24458823/33554432:ℚ) (6058455529835,6058455529859) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (20264519/33554432:ℚ) (4496469685161,4496469685188) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw381,pw407,![pw598,pw599,pw600,pw601]⟩

private theorem check_111110001 : CornerCheck form profiles criticalQ box_111110001 :=
  cornerCheck_leaf box_111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt153 pt135 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_split box_11111000 false check_111110000 check_111110001

private def box_11111001 : RayRectangle := box_1111100.half true true

private def pw602 := cornerPower qLo qHi (31402551/33554432:ℚ) (9002785746165,9002785746174) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (35706313/33554432:ℚ) (11035353424362,11035353424373) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (23123401/33554432:ℚ) (5542611605561,5542611605586) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw381,pw0,![pw602,pw603,pw604,pw604]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt110 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 true check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw605 := cornerPower qLo qHi (14699709/16777216:ℚ) (8109712657488,8109712657503) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (15708995/16777216:ℚ) (9009802117824,9009802117833) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (12563267/16777216:ℚ) (6322681136385,6322681136407) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (9417539/16777216:ℚ) (4004231626696,4004231626724) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw381,pw534,![pw605,pw606,pw607,pw608]⟩

private def pw609 := cornerPower qLo qHi (30499025/33554432:ℚ) (8595699349832,8595699349844) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (30318383/33554432:ℚ) (8515146785122,8515146785134) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (28221231/33554432:ℚ) (7600674378114,7600674378131) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (21929775/33554432:ℚ) (5096036350598,5096036350624) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw196,pw534,![pw609,pw610,pw611,pw612]⟩

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt156 pt137 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw613 := cornerPower qLo qHi (1947921/2097152:ℚ) (8895868813886,8895868813896) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (1984239/2097152:ℚ) (9160178911753,9160178911762) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (1722095/2097152:ℚ) (7317627798970,7317627798989) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (1459951/2097152:ℚ) (5632467134533,5632467134557) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw196,pw407,![pw613,pw614,pw615,pw616]⟩

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_leaf box_111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt154 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw617 := cornerPower qLo qHi (16251079/16777216:ℚ) (9507531505833,9507531505840) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (17303353/16777216:ℚ) (10501587044979,10501587044985) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (13109049/16777216:ℚ) (6763528338694,6763528338715) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw196,pw0,![pw617,pw618,pw619,pw619]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_leaf box_11111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def pw620 := cornerPower qLo qHi (32266343/33554432:ℚ) (9398432074320,9398432074327) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (30648217/33554432:ℚ) (8662438440215,8662438440227) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (26453913/33554432:ℚ) (6860200655485,6860200655505) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw407,pw407,![pw620,pw621,pw621,pw622]⟩

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_leaf box_11111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt158 pt149 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw623 := cornerPower qLo qHi (3949829/4194304:ℚ) (9092046023018,9092046023027) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (3652347/4194304:ℚ) (8030877015471,8030877015486) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (3914491/4194304:ℚ) (8963456689239,8963456689248) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (3128059/4194304:ℚ) (6282024147970,6282024147993) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw407,pw534,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (32698239/33554432:ℚ) (9598601452112,9598601452117) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (28119169/33554432:ℚ) (7557153325795,7557153325812) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (34410625/33554432:ℚ) (10407435314990,10407435314996) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw0,pw534,![pw627,pw628,pw629,pw628]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt161 pt151 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw630 := cornerPower qLo qHi (16682975/16777216:ℚ) (9911115849837,9911115849841) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (14774305/16777216:ℚ) (8175036982412,8175036982426) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (16871457/16777216:ℚ) (10089176691783,10089176691787) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw0,pw407,![pw630,pw631,pw632,pw631]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt160 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw633 := cornerPower qLo qHi (31834447/33554432:ℚ) (9199823920118,9199823920126) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (33177265/33554432:ℚ) (9822429669647,9822429669652) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (26885809/33554432:ℚ) (7038565525983,7038565526003) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (24788657/33554432:ℚ) (6188456677490,6188456677513) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw196,pw556,![pw633,pw634,pw635,pw636]⟩

private def pw637 := cornerPower qLo qHi (16467027/16777216:ℚ) (9708549674180,9708549674184) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (16038829/16777216:ℚ) (9311472382364,9311472382371) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (14990253/16777216:ℚ) (8365232287841,8365232287854) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (13941677/16777216:ℚ) (7456950869098,7456950869116) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw407,pw556,![pw637,pw638,pw639,pw640]⟩

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_leaf box_111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt164 pt160 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw641 := cornerPower qLo qHi (33601765/33554432:ℚ) (10022367231984,10022367231988) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (33507099/33554432:ℚ) (9977651217119,9977651217122) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (29312795/33554432:ℚ) (8071873246422,8071873246436) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw407,pw0,![pw641,pw642,pw643,pw643]⟩

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_leaf box_111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt159 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def pw644 := cornerPower qLo qHi (65632293/67108864:ℚ) (9653517792051,9653517792056) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (60196827/67108864:ℚ) (8417435649172,8417435649185) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (64391131/67108864:ℚ) (9365777722563,9365777722570) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (56002523/67108864:ℚ) (7506990393786,7506990393804) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw556,pw407,![pw644,pw645,pw646,pw647]⟩

private def pw648 := cornerPower qLo qHi (66967715/67108864:ℚ) (9966684250772,9966684250775) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (63055709/67108864:ℚ) (9059789106144,9059789106153) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (58861405/67108864:ℚ) (8123394672738,8123394672752) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw556,pw556,![pw648,pw649,pw649,pw650]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_leaf box_1111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt165 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw651 := cornerPower qLo qHi (34033661/33554432:ℚ) (10227310250418,10227310250423) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (30978051/33554432:ℚ) (8810660281861,8810660281871) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (33075203/33554432:ℚ) (9774580950855,9774580950859) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw0,pw556,![pw651,pw652,pw653,pw652]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_leaf box_1111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt168 pt163 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw654 := cornerPower qLo qHi (68303137/67108864:ℚ) (10283525328036,10283525328041) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (65914591/67108864:ℚ) (9719410977220,9719410977225) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (61720287/67108864:ℚ) (8757568073060,8757568073071) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw556,pw0,![pw654,pw655,pw656,pw656]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt166 pt168 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def pw657 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw657,pw658,pw658,pw658]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt170 pt169 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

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
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)], ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)], ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)], ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)], ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)], ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)], ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)], ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)], ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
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

end HlawkaCompactBox011Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)], ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)], ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)], ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)], ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)], ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)], ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)], ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)], ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaCompactBox011Chart2.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox011Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

