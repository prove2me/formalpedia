-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.positive_width_critical_half_weight_shell
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T11:05:16.245333+00:00
-- url     : https://prove2.me/submissions/ba44fe75-1889-4f9f-bd23-d2b80cad47e5

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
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
namespace HlawkaSchatten.Threshold
open Set
local notation "qC" => criticalQ
theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
local notation "qC" => criticalQ
theorem criticalQ_between_one_two : 1<qC ∧ qC<2 := by
  obtain ⟨ha,hb⟩ := criticalQ_rational_bounds
  constructor
  · exact (by norm_num : (1:ℝ)<((39624/25000:ℚ):ℝ)).trans_le ha
  · exact hb.trans_lt (by norm_num)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
local notation "qC" => criticalQ
theorem criticalQ_two_power : (2:ℝ)^qC=3 := by
  have h := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
    show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h],
    Real.exp_log (show (0:ℝ)<3 by norm_num)]
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem moment_taylor_lower_bounded {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : |x|≤B) (hy : |x+d|≤B) :
    moment q x+q*signedMoment q x*d+q*(q-1)/2*B^(q-2)*d^2≤moment q (x+d) := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q (x+d*t)-(moment q x+α*t+β*t^2)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*d*(signedMoment q (x+d*t)-signedMoment q x)-q*C*d^2*t) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert K.sub (H.add G) using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    let z := x+d*t
    have hz : |z|≤B := by
      have eq : z=(1-t)*x+t*(x+d) := by dsimp [z]; ring
      rw [eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht₁),abs_of_nonneg ht₀]
      have G := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
      have H := mul_le_mul_of_nonneg_left hy ht₀
      linarith only [G,H]
    have gain : C*d^2*t≤d*(signedMoment q z-signedMoment q x) := by
      rcases le_total 0 d with hd | hd
      · have H := signedMoment_sub_lower hq hq₂ hB (abs_le.mp hx).1 (abs_le.mp hz).2
          (by dsimp [z]; linarith only [mul_nonneg hd ht₀])
        change C*(z-x)≤_ at H
        have G := mul_le_mul_of_nonneg_left H hd
        dsimp [z] at G ⊢
        nlinarith only [G]
      · have H := signedMoment_sub_lower hq hq₂ hB (abs_le.mp hz).1 (abs_le.mp hx).2
          (by dsimp [z]; linarith only [mul_nonpos_of_nonpos_of_nonneg hd ht₀])
        change C*(x-z)≤_ at H
        have G := mul_le_mul_of_nonneg_left H (neg_nonneg.mpr hd)
        dsimp [z] at G ⊢
        nlinarith only [G]
    rw [(hder t).deriv]
    have H := mul_le_mul_of_nonneg_left gain hq₀.le
    change 0≤q*d*(signedMoment q z-signedMoment q x)-q*C*d^2*t
    linarith only [H]
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q x+α+β≤moment q (x+d) := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000

local notation "qC" => criticalQ

noncomputable def halfBinaryTail (r : ℝ) : ℝ :=
  2/(1+((1-r)/r)^(1/(qC-1)))

noncomputable def halfBinaryCost (r s : ℝ) : ℝ :=
  r*moment qC (2-s)+(1-r)*moment qC s

theorem halfBinaryTail_balance {r : ℝ} (hr : 0<r) (hr₂ : r≤1/2) :
    let t := halfBinaryTail r
    0<t ∧ t≤1 ∧ r*(2-t)^(qC-1)=(1-r)*t^(qC-1) := by
  let m := (1-r)/r
  let k := m^(1/(qC-1))
  let t := halfBinaryTail r
  have hR := sub_pos.mpr criticalQ_between_one_two.1
  have hm : 1≤m := (le_div_iff₀ hr).mpr (by linarith only [hr₂])
  have hk : 1≤k := Real.one_le_rpow hm (one_div_nonneg.mpr hR.le)
  have hk₀ : 0<1+k := by linarith only [hk]
  have ht : 0<t := div_pos (by norm_num) hk₀
  have ht₁ : t≤1 := (div_le_iff₀ hk₀).mpr (by linarith only [hk])
  refine ⟨ht,ht₁,?_⟩
  have he : 2-t=k*t := by
    dsimp only [t,halfBinaryTail]
    change 2-2/(1+k)=k*(2/(1+k))
    field_simp [hk₀.ne']
    <;> ring
  have hkPow : k^(qC-1)=m := by
    dsimp only [k]
    rw [←Real.rpow_mul (zero_le_one.trans hm),one_div,mul_comm, mul_inv_cancel₀ hR.ne',Real.rpow_one]
  change r*(2-t)^(qC-1)=(1-r)*t^(qC-1)
  rw [he,Real.mul_rpow (zero_le_one.trans hk) ht.le,hkPow]
  dsimp [m]
  field_simp [hr.ne']
  <;> ring

theorem halfBinaryTail_min {r s : ℝ} (hr : 0<r) (hr₂ : r≤1/2)
    (hs : 0≤s) (hs₂ : s≤2) :
    halfBinaryCost r (halfBinaryTail r)≤halfBinaryCost r s := by
  let t := halfBinaryTail r
  obtain ⟨ht,ht₁,hbal⟩ := halfBinaryTail_balance hr hr₂
  change 0<t at ht
  change t≤1 at ht₁
  change r*(2-t)^(qC-1)=(1-r)*t^(qC-1) at hbal
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let C := qC*(qC-1)/2*(2:ℝ)^(qC-2)
  have hC : 0≤C := mul_nonneg (div_nonneg
    (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _)
  have Taylor {x y : ℝ} (hx : 0≤x) (hx₂ : x≤2) (hy : 0≤y) (hy₂ : y≤2) :
      moment qC x+qC*x^(qC-1)*(y-x)+C*(y-x)^2≤moment qC y := by
    have H := moment_taylor_lower_bounded hq hq₂.le (by norm_num : (0:ℝ)<2)
      (x:=x) (d:=y-x) (by rwa [abs_of_nonneg hx])
      (by rwa [show x+(y-x)=y by ring,abs_of_nonneg hy])
    simpa only [C,show x+(y-x)=y by ring,signedMoment,if_pos hx] using H
  have H := mul_le_mul_of_nonneg_left (Taylor (x:=2-t) (y:=2-s)
    (by linarith only [ht₁]) (by linarith only [ht]) (by linarith only [hs₂]) (by linarith only [hs])) hr.le
  have J := mul_le_mul_of_nonneg_left (Taylor ht.le (ht₁.trans (by norm_num)) hs hs₂)
    (by linarith only [hr₂] : 0≤1-r)
  have E := congrArg (fun v : ℝ => qC*v*(t-s)) hbal
  have K₁ := mul_nonneg (mul_nonneg hr.le hC) (sq_nonneg (2-s-(2-t)))
  have K₂ := mul_nonneg (mul_nonneg (by linarith only [hr₂] : 0≤1-r) hC) (sq_nonneg (s-t))
  change r*moment qC (2-t)+(1-r)*moment qC t≤r*moment qC (2-s)+(1-r)*moment qC s
  nlinarith only [H,J,E,K₁,K₂]

theorem halfBinaryTail_cost {r : ℝ} (hr : 0<r) (hr₂ : r≤1/2) :
    halfBinaryCost r (halfBinaryTail r)=2*(1-r)*(halfBinaryTail r)^(qC-1) := by
  let t := halfBinaryTail r
  obtain ⟨ht,ht₁,hbal⟩ := halfBinaryTail_balance hr hr₂
  change 0<t at ht
  change t≤1 at ht₁
  change r*(2-t)^(qC-1)=(1-r)*t^(qC-1) at hbal
  have power (x : ℝ) (hx : 0<x) : moment qC x=x*x^(qC-1) := by
    calc
      _ = x^(1+(qC-1)) := by rw [moment,abs_of_pos hx]; congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
  change r*moment qC (2-t)+(1-r)*moment qC t=2*(1-r)*t^(qC-1)
  rw [power (2-t) (by linarith only [ht₁]),power t ht]
  calc
    _ = (r*(2-t)^(qC-1))*(2-t)+(1-r)*t^(qC-1)*t := by ring
    _ = _ := by rw [hbal]; ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2400000

local notation "qC" => criticalQ

private theorem critical_half_binary_upper_slack {r : ℝ} (hr : 0<r) (hr₂ : r≤1/2) :
    1-halfBinaryCost r (halfBinaryTail r)≤8*(1/2-r)^2 := by
  let t := halfBinaryTail r
  let d : ℝ := 1/2-r
  let z : ℝ := t-1
  let C := 3*qC*(qC-1)/8
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  obtain ⟨ht,ht₁,_⟩ := halfBinaryTail_balance hr hr₂
  change 0<t at ht
  change t≤1 at ht₁
  have hq₀ := zero_lt_one.trans hq
  have hC : 0<C := by dsimp [C]; positivity
  have hr' : 0≤1-r := by linarith only [hr₂]
  have pow : (2:ℝ)^(qC-2)=3/4 := by
    rw [show qC-2=qC+(-2) by ring,Real.rpow_add (by norm_num),criticalQ_two_power]
    norm_num
  have Taylor {v : ℝ} (hv : |1+v|≤2) :
      1+qC*v+C*v^2≤moment qC (1+v) := by
    have H := moment_taylor_lower_bounded hq hq₂.le (by norm_num : (0:ℝ)<2)
      (x:=1) (by norm_num) hv
    have p : moment qC 1=1 := by simp [moment]
    have j : signedMoment qC 1=1 := by simp [signedMoment]
    rw [p,j,mul_one,pow] at H
    dsimp [C]
    linarith only [H]
  have hZ : |1+z|≤2 := by dsimp [z]; rw [show 1+(t-1)=t by ring,abs_of_pos ht]; linarith only [ht₁]
  have hNZ : |1+ -z|≤2 := by
    dsimp [z]
    rw [show 1+ -(t-1)=2-t by ring,abs_of_nonneg (by linarith only [ht₁])]
    linarith only [ht]
  have H := mul_le_mul_of_nonneg_left (Taylor hNZ) hr.le
  have J := mul_le_mul_of_nonneg_left (Taylor hZ) hr'
  rw [show 1+ -z=2-t by dsimp [z]; ring] at H
  rw [show 1+z=t by dsimp [z]; ring] at J
  have low : 1+2*qC*d*z+C*z^2≤halfBinaryCost r t := by
    unfold halfBinaryCost
    dsimp only [d]
    linarith only [H,J]
  have hq₃ : (3/2:ℝ)≤qC := (show (3/2:ℝ)≤((39624/25000:ℚ):ℝ) by norm_num).trans
    criticalQ_rational_bounds.1
  have hSquare : qC^2≤8*C := by
    have J := mul_nonneg hq₀.le (show 0≤2*qC-3 by linarith only [hq₃])
    dsimp [C]
    nlinarith only [J]
  have P : 0≤C*(C*z^2+2*qC*d*z+8*d^2) := by
    have H := add_nonneg (sq_nonneg (C*z+qC*d))
      (mul_nonneg (sub_nonneg.mpr hSquare) (sq_nonneg d))
    nlinarith only [H]
  have Q := nonneg_of_mul_nonneg_right P hC
  change 1-halfBinaryCost r t≤8*d^2
  linarith only [low,Q]

private theorem critical_half_binary_lower_slack {r : ℝ} (hr : 0<r) (hr₂ : r≤1/2)
    (hr₃ : 1/2-r≤1/25) :
    (9/2)*(1/2-r)^2≤1-halfBinaryCost r (halfBinaryTail r) := by
  let d : ℝ := 1/2-r
  let B : ℝ := 22/25
  let C := qC*(qC-1)/2*B^(qC-2)
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  have hD₀ : 0≤d := sub_nonneg.mpr hr₂
  have hD₁ : d≤1/25 := hr₃
  have hB : 0<B := by norm_num [B]
  have hB₁ : B≤1 := by norm_num [B]
  have hm : 0≤1-r := by linarith only [hr₂]
  have prod : B^(qC-2)≤25/22 := by
    calc
      _ ≤ B^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hB hB₁ (by linarith only [hq])
      _ = _ := by rw [Real.rpow_neg_one]; norm_num [B]
  have hqL : (19/12:ℝ)≤qC :=
    (show (19/12:ℝ)≤((39624/25000:ℚ):ℝ) by norm_num).trans criticalQ_rational_bounds.1
  have hqH : qC≤(8/5:ℝ) :=
    criticalQ_rational_bounds.2.trans (show ((396241/250000:ℚ):ℝ)≤(8/5:ℝ) by norm_num)
  have hC : C≤6/11 := by
    have H := mul_le_mul hqH (show qC-1≤3/5 by linarith only [hqH])
      (sub_nonneg.mpr hq.le) (by norm_num)
    have J := mul_le_mul (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤2))
      prod (Real.rpow_nonneg hB.le _) (by norm_num)
    dsimp [C]
    linarith only [J]
  have Taylor {v : ℝ} (hv : B≤1+v) : moment qC (1+v)≤1+qC*v+C*v^2 := by
    have H := moment_taylor_upper_smooth hq hq₂.le hB (Or.inl ⟨hB₁,hv⟩)
    simpa only [show moment qC 1=1 by simp [moment],
      show signedMoment qC 1=1 by simp [signedMoment],mul_one,C] using H
  have H := mul_le_mul_of_nonneg_left (Taylor (v:=3*d) (by dsimp [B]; linarith only [hD₀])) hr.le
  have J := mul_le_mul_of_nonneg_left (Taylor (v:= -(3*d)) (by dsimp [B]; linarith only [hD₁])) hm
  have cost : halfBinaryCost r (1-3*d)≤1-(6*qC-9*C)*d^2 := by
    unfold halfBinaryCost
    rw [show 2-(1-3*d)=1+3*d by ring,show 1-3*d=1+ -(3*d) by ring]
    dsimp only [d] at H J ⊢
    linarith only [H,J]
  have mm := halfBinaryTail_min hr hr₂ (s:=1-3*d)
    (by linarith only [hD₁]) (by linarith only [hD₀])
  have price := mul_le_mul_of_nonneg_right (show (9/2:ℝ)≤6*qC-9*C by linarith only [hqL,hC]) (sq_nonneg d)
  change (9/2)*d^2≤_
  linarith only [cost,mm,price]

theorem critical_half_binary_slack {r : ℝ} (hr : 0<r) (hr₂ : r≤1/2)
    (hr₃ : 1/2-r≤1/25) :
    (9/2)*(1/2-r)^2≤1-halfBinaryCost r (halfBinaryTail r) ∧
    1-halfBinaryCost r (halfBinaryTail r)≤8*(1/2-r)^2 :=
  ⟨critical_half_binary_lower_slack hr hr₂ hr₃,critical_half_binary_upper_slack hr hr₂⟩


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2400000

def halfTransverseDiag (a b c u v : ℝ) : ℝ :=
  2*a-b*(u+v)+c*(u-v)^2

def halfTransverseOffDiag (a b c u v w : ℝ) : ℝ :=
  a-b*w+c*(u-w)*(v-w)

noncomputable def halfTransverseTrace (A B C : ℝ) : ℝ := 2*(A+B-C)/3

theorem halfTransverse_in_coordinates (a b c u v w s t : ℝ) :
    a*(s^2+t^2+(-s-t)^2)-b*(u*s^2+v*t^2+w*(-s-t)^2)+c*(u*s+v*t+w*(-s-t))^2=
      halfTransverseDiag a b c u w*s^2+2*halfTransverseOffDiag a b c u v w*s*t+
        halfTransverseDiag a b c v w*t^2 := by
  unfold halfTransverseDiag halfTransverseOffDiag
  ring

theorem halfTransverse_trace_formula {u v w : ℝ} (hsum : u+v+w=1) (a b c : ℝ) :
    halfTransverseTrace (halfTransverseDiag a b c u w) (halfTransverseDiag a b c v w)
        (halfTransverseOffDiag a b c u v w)=
      2*a-(2/3)*b+c*(2/3-2*(u*v+u*w+v*w)) := by
  have hw : w=1-u-v := by linarith only [hsum]
  rw [hw]
  unfold halfTransverseTrace halfTransverseDiag halfTransverseOffDiag
  ring

theorem halfTransverse_det_formula {u v w : ℝ} (hsum : u+v+w=1) (a b c : ℝ) :
    halfTransverseDiag a b c u w*halfTransverseDiag a b c v w-
        (halfTransverseOffDiag a b c u v w)^2=
      3*a^2-2*a*b+2*a*c+(u*v+u*w+v*w)*(b^2-c*(6*a+b))+9*b*c*(u*v*w) := by
  have hw : w=1-u-v := by linarith only [hsum]
  rw [hw]
  unfold halfTransverseDiag halfTransverseOffDiag
  ring

private theorem halfTransverse_nonneg_of_pos_trace_det {A B C : ℝ}
    (hT : 0<halfTransverseTrace A B C) (hD : 0<A*B-C^2) (s t : ℝ) :
    0≤A*s^2+2*C*s*t+B*t^2 := by
  have hAB : 0<A*B := by linarith only [hD,sq_nonneg C]
  have hA : 0<A := by
    by_contra! hA
    have hAN : A≠0 := by
      intro h
      rw [h,zero_mul] at hAB
      exact (lt_irrefl _ hAB)
    have hA₀ := lt_of_le_of_ne hA hAN
    have hB₀ : B<0 := by
      by_contra! hB
      exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hA hB) hAB
    have hC : C<A+B := by unfold halfTransverseTrace at hT; linarith only [hT]
    have hSum : A+B<0 := add_neg hA₀ hB₀
    have hSquare : (A+B)^2<C^2 := by
      have H := mul_pos (show 0<A+B-C by linarith only [hC])
        (show 0< -C-(A+B) by linarith only [hC,hSum])
      nlinarith only [H]
    nlinarith only [hSquare,hD,sq_nonneg A,sq_nonneg B,hAB]
  have hClear : 0≤A*(A*s^2+2*C*s*t+B*t^2) := by
    calc
      _ ≤ (A*s+C*t)^2+(A*B-C^2)*t^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg t))
      _ = _ := by ring
  exact nonneg_of_mul_nonneg_right hClear hA

theorem halfTransverse_lower_of_trace_det {A B C : ℝ}
    (hT : 0<halfTransverseTrace A B C) (hD : 0<A*B-C^2) (s t : ℝ) :
    ((A*B-C^2)/(3*halfTransverseTrace A B C))*(s^2+t^2+(-s-t)^2)≤
      A*s^2+2*C*s*t+B*t^2 := by
  let T := halfTransverseTrace A B C
  let D := A*B-C^2
  let k := D/(3*T)
  have hK : 0<k := div_pos hD (mul_pos (by norm_num) hT)
  have hEq : 3*T*k=D := by
    dsimp only [k]
    rw [mul_comm (3*T),div_mul_cancel₀ _ (mul_pos (by norm_num : (0:ℝ)<3) hT).ne']
  have hDiscrim : 12*D≤9*T^2 := by
    have E : 9*T^2-12*D=(A+B-4*C)^2+3*(A-B)^2 := by
      dsimp [T,D,halfTransverseTrace]
      ring
    have K := add_nonneg (sq_nonneg (A+B-4*C))
      (mul_nonneg (by norm_num : (0:ℝ)≤3) (sq_nonneg (A-B)))
    linarith only [E,K]
  have hKsmall : 4*k≤T := by
    dsimp only [k]
    rw [←mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) hT)]
    nlinarith only [hDiscrim]
  have hT' : 0<halfTransverseTrace (A-2*k) (B-2*k) (C-k) := by
    have E : halfTransverseTrace (A-2*k) (B-2*k) (C-k)=T-2*k := by
      dsimp [T,halfTransverseTrace]; ring
    rw [E]
    linarith only [hK,hKsmall]
  have hD' : 0<(A-2*k)*(B-2*k)-(C-k)^2 := by
    have J : (A-2*k)*(B-2*k)-(C-k)^2=D-3*T*k+3*k^2 := by
      dsimp [D,T,halfTransverseTrace]; ring
    rw [J,hEq,sub_self,zero_add]
    positivity
  have H := halfTransverse_nonneg_of_pos_trace_det hT' hD' s t
  change k*(s^2+t^2+(-s-t)^2)≤_
  nlinarith only [H]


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2300000

local notation "qC" => criticalQ

def halfRayWeights (r : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons r (fun i => (1-r)*u i)

noncomputable def halfRayCoefficients (r β : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (1-u i)/2+β*(1/2-r)*(u i-1/3)

def halfRayBase (t : ℝ) : Fin 4 → ℝ := Fin.cons (2-t) (fun _ => -t)

def halfRayDirection (k U : ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons (-k*U) (fun i => y i-k*U)

theorem halfRayCoefficients_sum {u : Fin 3 → ℝ} (hu : ∑ i,u i=1) (r β : ℝ) :
    (∑ i,halfRayCoefficients r β u i)=1 := by
  rw [Fin.sum_univ_three] at hu ⊢
  unfold halfRayCoefficients
  have H := congrArg (fun v : ℝ => β*(1/2-r)*v) hu
  linarith only [hu,H]

theorem halfRayCoefficients_nonneg {r β : ℝ} {u : Fin 3 → ℝ}
    (hβ₀ : 0≤β*(1/2-r)) (hβ₁ : β*(1/2-r)≤1/2) (hu : ∀ i,u i≤1) (i : Fin 3) :
    0≤halfRayCoefficients r β u i := by
  have h := mul_nonneg (sub_nonneg.mpr hβ₁) (sub_nonneg.mpr (hu i))
  unfold halfRayCoefficients
  nlinarith only [h,hβ₀]

theorem halfRay_signed_displacements {y : Fin 3 → ℝ} (hy : ∑ j,y j=0) (t k U : ℝ)
    (i : Fin 4) :
    (signCenters (1+y 0) (1+y 1) (1+y 2) i-(2*t-1+2*k*U))/2=
      halfRayBase t i+halfRayDirection k U y i := by
  rw [Fin.sum_univ_three] at hy
  fin_cases i
  · change ((1+y 0)+(1+y 1)+(1+y 2)-(2*t-1+2*k*U))/2=(2-t)+ -k*U
    linarith only [hy]
  · change ((1+y 0)-(1+y 1)-(1+y 2)-(2*t-1+2*k*U))/2= -t+(y 0-k*U)
    linarith only [hy]
  · change (- (1+y 0)+(1+y 1)-(1+y 2)-(2*t-1+2*k*U))/2= -t+(y 1-k*U)
    linarith only [hy]
  · change (- (1+y 0)-(1+y 1)+(1+y 2)-(2*t-1+2*k*U))/2= -t+(y 2-k*U)
    linarith only [hy]

private theorem half_weighted_square_shift {u y : Fin 3 → ℝ}
    (hu : ∑ i,u i=1) (a : ℝ) :
    (∑ i,u i*(y i-a)^2)=(∑ i,u i*(y i)^2)-2*a*(∑ i,u i*y i)+a^2 := by
  calc
    _ = ∑ i,(u i*(y i)^2-(2*a)*(u i*y i)+u i*a^2) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ←Finset.mul_sum,←Finset.sum_mul,hu,one_mul]

theorem halfRayInnerCurvature_zero {r t : ℝ} {u y : Fin 3 → ℝ}
    (hr : 0<r) (hr₁ : r≤1/2) (ht : 0<t) (ht₁ : t≤1) (hu : ∑ i,u i=1) :
    let U := ∑ i,u i*y i
    let n := (1-r)*t^(qC-2)
    let M := r*(2-t)^(qC-2)+n
    momentRayCurvature qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection (n/M) U y) 0=
      n*(∑ i,u i*(y i)^2)-(n^2/M)*U^2 := by
  let U := ∑ i,u i*y i
  let n := (1-r)*t^(qC-2)
  let top := r*(2-t)^(qC-2)
  let M := top+n
  let k := n/M
  have hTop : 0<top := mul_pos hr (Real.rpow_pos_of_pos (by linarith only [ht₁]) _)
  have hn : 0<n := mul_pos (by linarith only [hr₁]) (Real.rpow_pos_of_pos ht _)
  have hM : 0<M := add_pos hTop hn
  dsimp only
  change momentRayCurvature qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection k U y) 0=_
  unfold momentRayCurvature
  rw [Fin.sum_univ_succ]
  simp only [zero_mul,add_zero,halfRayWeights,halfRayBase,halfRayDirection,
    Fin.cons_zero,Fin.cons_succ,abs_of_pos (show 0<2-t by linarith only [ht₁]),abs_neg,abs_of_pos ht]
  calc
    _ = top*(k*U)^2+n*(∑ i,u i*(y i-k*U)^2) := by
      simp only [Finset.mul_sum]
      congr 1
      · dsimp [top]; ring
      · exact Finset.sum_congr rfl (fun i _ => by dsimp [n]; ring)
    _ = _ := by
      rw [half_weighted_square_shift hu (k*U)]
      change top*(k*U)^2+n*((∑ i,u i*(y i)^2)-2*(k*U)*U+(k*U)^2)=
        n*(∑ i,u i*(y i)^2)-(n^2/M)*U^2
      dsimp only [k]
      field_simp [hM.ne']
      dsimp only [M]
      ring


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem affineMoment_abs_bounds {x y η t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hy : |y|≤η) : |x|-η≤|x+t*y| ∧ |x+t*y|≤|x|+η := by
  have h : |t*y|≤η := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact ((mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans_eq (one_mul _)).trans hy
  have J := abs_add_le (x+t*y) (-(t*y))
  rw [add_neg_cancel_right,abs_neg] at J
  have K := abs_add_le x (t*y)
  constructor <;> linarith only [h,J,K]

theorem momentRayCurvature_lower_unit {ι : Type*} [Fintype ι] {q η t : ℝ}
    (hq : q≤2) (hη : η<1) (ht : t∈Icc (0:ℝ) 1)
    {a y : ι → ℝ} (ha : ∀ i,0≤a i) (hy : ∀ i,|y i|≤η) :
    (1+η)^(q-2)*(∑ i,a i*(y i)^2)≤momentRayCurvature q a (fun _ => 1) y t := by
  have hsign (i : ι) : 0 < |1+t*y i| := by
    have H := (affineMoment_abs_bounds (x:=1) ht (hy i)).1
    rw [abs_one] at H
    linarith only [H,hη]
  unfold momentRayCurvature
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ =>?_ )
  have bound := (affineMoment_abs_bounds (x:=1) ht (hy i)).2
  rw [abs_one] at bound
  have H := Real.rpow_le_rpow_of_nonpos (hsign i) bound (sub_nonpos.mpr hq)
  have G := mul_le_mul_of_nonneg_right H (mul_nonneg (ha i) (sq_nonneg (y i)))
  linarith only [G]

theorem affineMoment_separation {s η t x y : ℝ} (hs : 0<s) (hη : η<s)
    (ht : t∈Icc (0:ℝ) 1) (hx : s≤|x|) (hy : |y|≤η) :
    0<(1-η/s)*|x| ∧ (1-η/s)*|x|≤|x+t*y| := by
  have hη₀ : 0≤η := (abs_nonneg _).trans hy
  have hrat : η/s<1 := (div_lt_iff₀ hs).mpr (by simpa only [one_mul] using hη)
  have J := (affineMoment_abs_bounds (x:=x) ht hy).1
  have H := mul_le_mul_of_nonneg_left hx (div_nonneg hη₀ hs.le)
  have E : η/s*s=η := div_mul_cancel₀ _ hs.ne'
  exact ⟨mul_pos (sub_pos.mpr hrat) (hs.trans_le hx),by nlinarith only [H,E,J]⟩

theorem momentRayCurvature_upper_separated {ι : Type*} [Fintype ι] {q s η t : ℝ}
    (hq : q≤2) (hs : 0<s) (hη : η<s) (ht : t∈Icc (0:ℝ) 1)
    {w x y : ι → ℝ} (hw : ∀ i,0≤w i) (hx : ∀ i,s≤|x i|) (hy : ∀ i,|y i|≤η) :
    momentRayCurvature q w x y t≤(1-η/s)^(q-2)*momentRayCurvature q w x y 0 := by
  have hratio : 0≤1-η/s :=
    sub_nonneg.mpr ((div_lt_iff₀ hs).mpr (by simpa only [one_mul] using hη)).le
  unfold momentRayCurvature
  simp only [zero_mul,add_zero,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ =>?_ )
  obtain ⟨hP,hB⟩ := affineMoment_separation hs hη ht (hx i) (hy i)
  have H := Real.rpow_le_rpow_of_nonpos hP hB (sub_nonpos.mpr hq)
  rw [Real.mul_rpow hratio (abs_nonneg _)] at H
  have J := mul_le_mul_of_nonneg_right H (mul_nonneg (hw i) (sq_nonneg (y i)))
  linarith only [J]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem convexOn_rpow_nonpos {p : ℝ} (hp : p≤0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ => x^p) := by
  have der (x : ℝ) (hx : 0<x) : HasDerivAt (fun y : ℝ => y^p) (p*x^(p-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have mono : MonotoneOn (deriv (fun x : ℝ => x^p)) (interior (Ioi (0:ℝ))) := by
    intro x hx y hy hxy
    have hx' : 0<x := interior_subset hx
    have hy' : 0<y := interior_subset hy
    rw [(der x hx').deriv,(der y hy').deriv]
    exact mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow_of_nonpos hx' hxy (by linarith only [hp])) hp
  exact mono.convexOn_of_deriv (convex_Ioi 0)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt)

private theorem rpow_tangent_unit {p z : ℝ} (hp : p≤0) (hz : 0≤z) :
    1+p*z≤(1+z)^p := by
  rcases eq_or_lt_of_le hz with he | he
  · rw [←he,mul_zero,add_zero,Real.one_rpow]
  · have der : HasDerivAt (fun x : ℝ => x^p) p 1 := by
      simpa only [Real.one_rpow,mul_one] using
        (Real.hasDerivAt_rpow_const (p:=p) (x:=1) (Or.inl (by norm_num : (1:ℝ)≠0)))
    have H := (convexOn_rpow_nonpos hp).le_slope_of_hasDerivAt (x:=1) (y:=1+z)
      (by norm_num) (by change 0<1+z; linarith only [he])
      (by linarith only [he]) der
    rw [slope_def_field,Real.one_rpow,add_sub_cancel_left,le_div_iff₀ he] at H
    linarith only [H]

private theorem rpow_chord_unit {p m t : ℝ} (hp : p≤0) (hm : 0≤m) (hm₁ : m<1)
    (ht : t∈Icc (0:ℝ) 1) :
    (1-t*m)^p≤1+t*((1-m)^p-1) := by
  have H := (convexOn_rpow_nonpos hp).2
    (show (1:ℝ)∈Ioi 0 by norm_num) (show (1-m:ℝ)∈Ioi 0 from sub_pos.mpr hm₁)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at H
  rw [show 1-t+t*(1-m)=1-t*m by ring] at H
  linarith only [H]

private theorem abs_affine_scaled {x y η t : ℝ} (ht : t∈Icc (0:ℝ) 1) (h : |y|≤η) :
    |x|-t*η≤|x+t*y| ∧ |x+t*y|≤|x|+t*η := by
  have G : |t*y|≤t*η := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left h ht.1
  have H := abs_add_le x (t*y)
  have J := abs_add_le (x+t*y) (-(t*y))
  rw [add_neg_cancel_right,abs_neg] at J
  constructor <;> linarith only [G,H,J]

theorem momentRayCurvature_lower_linear_unit {ι : Type*} [Fintype ι] {q η t : ℝ}
    (hq : q≤2) (hη₀ : 0≤η) (hη : η<1) (ht : t∈Icc (0:ℝ) 1)
    {a y : ι → ℝ} (ha : ∀ i,0≤a i) (hy : ∀ i,|y i|≤η) :
    (1-(2-q)*η*t)*(∑ i,a i*(y i)^2)≤momentRayCurvature q a (fun _ => 1) y t := by
  have hηt : t*η≤η := (mul_le_mul_of_nonneg_right ht.2 hη₀).trans_eq (one_mul _)
  have pow := rpow_tangent_unit (p:=q-2) (z:=t*η) (sub_nonpos.mpr hq) (mul_nonneg ht.1 hη₀)
  unfold momentRayCurvature
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨lo,hi⟩ := abs_affine_scaled (x:=1) ht (hy i)
  simp only [abs_one] at lo hi
  have hpos : 0 < |1+t*y i| := by linarith only [lo,hηt,hη]
  have V := pow.trans (Real.rpow_le_rpow_of_nonpos hpos hi (sub_nonpos.mpr hq))
  have W := mul_le_mul_of_nonneg_right V (mul_nonneg (ha i) (sq_nonneg (y i)))
  linarith only [W]

theorem momentRayCurvature_upper_linear_separated {ι : Type*} [Fintype ι] {q s η t : ℝ}
    (hq : q≤2) (hs : 0<s) (hη₀ : 0≤η) (hη : η<s) (ht : t∈Icc (0:ℝ) 1)
    {w x y : ι → ℝ} (hw : ∀ i,0≤w i) (hx : ∀ i,s≤|x i|) (hy : ∀ i,|y i|≤η) :
    momentRayCurvature q w x y t≤
      (1+t*((1-η/s)^(q-2)-1))*momentRayCurvature q w x y 0 := by
  have hm : 0≤η/s := div_nonneg hη₀ hs.le
  have hm₁ : η/s<1 := (div_lt_iff₀ hs).mpr (by simpa only [one_mul] using hη)
  have P := rpow_chord_unit (sub_nonpos.mpr hq) hm hm₁ ht
  have htm : t*(η/s)<1 := ((mul_le_mul_of_nonneg_right ht.2 hm).trans_eq (one_mul _)).trans_lt hm₁
  have hbase : 0<1-t*(η/s) := sub_pos.mpr htm
  unfold momentRayCurvature
  simp only [zero_mul,add_zero,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have A := (abs_affine_scaled (x:=x i) ht (hy i)).1
  have B := mul_le_mul_of_nonneg_left (hx i) (mul_nonneg ht.1 hm)
  have G : t*(η/s)*s=t*η := by rw [mul_assoc,div_mul_cancel₀ _ hs.ne']
  have hC : (1-t*(η/s))*|x i|≤|x i+t*y i| := by linarith only [A,B,G]
  have C := Real.rpow_le_rpow_of_nonpos (mul_pos hbase (hs.trans_le (hx i))) hC (sub_nonpos.mpr hq)
  rw [Real.mul_rpow hbase.le (abs_nonneg _)] at C
  have D := C.trans (mul_le_mul_of_nonneg_right P (Real.rpow_nonneg (abs_nonneg _) _))
  have E := mul_le_mul_of_nonneg_right D (mul_nonneg (hw i) (sq_nonneg (y i)))
  linarith only [E]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2400000

local notation "qC" => criticalQ

theorem halfRayOrigin_value {r β k : ℝ} {u y : Fin 3 → ℝ} (hu : ∑ i,u i=1) :
    let t := halfBinaryTail r
    let U := ∑ i,u i*y i
    momentRayValue qC (halfRayCoefficients r β u) (fun _ => 1) y 0-
      momentRayValue qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection k U y) 0=
      1-halfBinaryCost r t := by
  let t := halfBinaryTail r
  let U := ∑ i,u i*y i
  have out : momentRayValue qC (halfRayCoefficients r β u) (fun _ => 1) y 0=1 := by
    unfold momentRayValue
    simp only [zero_mul,add_zero,show moment qC 1=1 by simp [moment],mul_one]
    exact halfRayCoefficients_sum hu r β
  have inn : momentRayValue qC (halfRayWeights r u) (halfRayBase t)
      (halfRayDirection k U y) 0=halfBinaryCost r t := by
    unfold momentRayValue halfBinaryCost
    rw [Fin.sum_univ_succ]
    simp only [zero_mul,add_zero,halfRayWeights,halfRayBase,Fin.cons_zero,Fin.cons_succ,moment_even]
    congr 1
    calc
      _ = (1-r)*(∑ i,u i)*moment qC t := by
        rw [Finset.mul_sum,Finset.sum_mul]
      _ = _ := by rw [hu,mul_one]
  dsimp only
  change momentRayValue qC (halfRayCoefficients r β u) (fun _ => 1) y 0-
    momentRayValue qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection k U y) 0=_
  rw [out,inn]

theorem halfRayOrigin_slope {r β k : ℝ} {u y : Fin 3 → ℝ}
    (hr : 0<r) (hr₂ : r≤1/2) (hu : ∑ i,u i=1) (hy : ∑ i,y i=0) :
    let t := halfBinaryTail r
    let U := ∑ i,u i*y i
    momentRaySlope qC (halfRayCoefficients r β u) (fun _ => 1) y 0-
      momentRaySlope qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection k U y) 0=
      qC*(β*(1/2-r)-(1-halfBinaryCost r t)/2)*U := by
  let t := halfBinaryTail r
  let U := ∑ i,u i*y i
  let d : ℝ := 1/2-r
  let A : ℝ := 1/2-β*d
  let C := (1-r)*t^(qC-1)
  obtain ⟨ht,ht₁,hbal⟩ := halfBinaryTail_balance hr hr₂
  change 0<t at ht
  change t≤1 at ht₁
  change r*(2-t)^(qC-1)=C at hbal
  have out : momentRaySlope qC (halfRayCoefficients r β u) (fun _ => 1) y 0= -qC*A*U := by
    unfold momentRaySlope
    simp only [zero_mul,add_zero,show signedMoment qC 1=1 by simp [signedMoment],mul_one]
    calc
      _ = ∑ i,(qC*(1/2-β*d/3)*y i-(qC*A)*(u i*y i)) := by
        exact Finset.sum_congr rfl (fun i _ => by dsimp [halfRayCoefficients,A,d]; ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hy,mul_zero,zero_sub]
        dsimp only [U]
        ring
  have inn : momentRaySlope qC (halfRayWeights r u) (halfRayBase t)
      (halfRayDirection k U y) 0= -qC*C*U := by
    unfold momentRaySlope
    rw [Fin.sum_univ_succ]
    have pos : signedMoment qC (2-t)=(2-t)^(qC-1) :=
      if_pos (by linarith only [ht₁])
    have neg : signedMoment qC (-t)= -(t^(qC-1)) := by
      simp only [signedMoment,if_neg (show ¬(0:ℝ)≤ -t by linarith only [ht]),neg_neg]
    simp only [zero_mul,add_zero,halfRayWeights,halfRayBase,halfRayDirection,Fin.cons_zero,
      Fin.cons_succ,pos,neg]
    calc
      _ = (r*(2-t)^(qC-1))*(qC*(-k*U))+
          ∑ i,((-qC*C)*(u i*y i)+(qC*C*k*U)*u i) := by
        congr 1
        · ring
        · exact Finset.sum_congr rfl (fun i _ => by dsimp [C]; ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hu,mul_one,hbal]
        change _*(qC*(-k*U))+((-qC*C)*U+(qC*C*k*U))=_
        ring
  have cost : halfBinaryCost r t=2*C := by
    simpa only [C,t,mul_assoc] using halfBinaryTail_cost hr hr₂
  dsimp only
  change momentRaySlope qC (halfRayCoefficients r β u) (fun _ => 1) y 0-
    momentRaySlope qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection k U y) 0=
    qC*(β*d-(1-halfBinaryCost r t)/2)*U
  rw [out,inn,cost]
  dsimp only [A]
  ring

theorem halfRayOrigin_pay_slope {d s β U : ℝ} (hd : 0≤d) (hβ : 2*d≤β)
    (hlo : (9/2)*d^2≤s) (hhi : s≤8*d^2) :
    0≤s+qC*(β*d-s/2)*U+
      qC*(qC-1)*(qC*β^2/(9*(qC-1))*U^2)/2 := by
  have hq : 1<qC := criticalQ_between_one_two.1
  have hq₀ := zero_lt_one.trans hq
  have hs : 0≤s := (mul_nonneg (by norm_num) (sq_nonneg d)).trans hlo
  have hBd : |β*d-s/2|≤β*d := by
    rw [abs_le]
    have K := mul_le_mul_of_nonneg_right hβ hd
    constructor <;> nlinarith only [hs,hhi,K]
  have hLoss : -(qC*β*d * |U|)≤qC*(β*d-s/2)*U := by
    have H : -(|β*d-s/2| * |U|)≤(β*d-s/2)*U := by
      rw [←abs_mul]
      exact neg_abs_le _
    have G := mul_le_mul_of_nonneg_left
      ((neg_le_neg (mul_le_mul_of_nonneg_right hBd (abs_nonneg _))).trans H) hq₀.le
    linarith only [G]
  have hcost : qC*(qC-1)*(qC*β^2/(9*(qC-1))*U^2)/2=(qC*β)^2*U^2/18 := by
    field_simp [(sub_pos.mpr hq).ne']
    <;> ring
  rw [hcost]
  have H := sq_nonneg (3*d-qC*β * |U| / 3)
  have G := sq_abs U
  nlinarith only [hlo,hLoss,H,congrArg (fun v : ℝ => (qC*β)^2*v) G]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3500000

local notation "qC" => criticalQ

theorem critical_half_local_chart_of_curvature (integrate : Bool) {r β η : ℝ} {u y : Fin 3 → ℝ}
    (hr : 0<r) (hr₁ : r≤1/2) (hr₂ : 1/2-r≤1/25) (hβ : 2*(1/2-r)≤β)
    (hβ₁ : β*(1/2-r)≤1/2) (hη : η<1)
    (hu : ∑ i,u i=1) (hu₀ : ∀ i,0≤u i)
    (hy : ∑ i,y i=0) (hy₁ : ∀ i,|y i|≤η) :
    let d := (1:ℝ)/2-r
    let t := halfBinaryTail r
    let n := (1-r)*t^(qC-2)
    let M := r*(2-t)^(qC-2)+n
    let k := n/M
    let Hraw := (1-(1+k)*η/t)^(qC-2)
    let L := if integrate then 1-(2-qC)*η/3 else (1+η)^(qC-2)
    let H := if integrate then 1+(Hraw-1)/3 else Hraw
    let ρ := qC*β^2/(9*(qC-1))
    let U := ∑ i,u i*y i
    (1+k)*η<t →
    ρ*U^2≤L*(∑ i,halfRayCoefficients r β u i*(y i)^2)-
      H*momentRayCurvature qC (halfRayWeights r u) (halfRayBase t) (halfRayDirection k U y) 0 →
    RayBudget qC (halfRayWeights r u) (halfRayCoefficients r β u) (fun i => 1+y i)
      (2*t-1+2*k*(∑ i,u i*y i)) := by
  dsimp only
  let d : ℝ := 1/2-r
  let t := halfBinaryTail r
  let n := (1-r)*t^(qC-2)
  let top := r*(2-t)^(qC-2)
  let M := top+n
  let k := n/M
  let Hraw := (1-(1+k)*η/t)^(qC-2)
  let L := if integrate then 1-(2-qC)*η/3 else (1+η)^(qC-2)
  let H := if integrate then 1+(Hraw-1)/3 else Hraw
  let ρ := qC*β^2/(9*(qC-1))
  let U := ∑ i,u i*y i
  let α := halfRayCoefficients r β u
  let w := halfRayWeights r u
  let x := halfRayBase t
  let v := halfRayDirection k U y
  intro hSep curvatureBudget
  change 2*d≤β at hβ
  change (1+k)*η<t at hSep
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  obtain ⟨ht,ht₁,_⟩ := halfBinaryTail_balance hr hr₁
  change 0<t at ht
  change t≤1 at ht₁
  have hη₀ : 0≤η := (abs_nonneg _).trans (hy₁ 0)
  have hTop : 0<top := mul_pos hr (Real.rpow_pos_of_pos (by linarith only [ht₁]) _)
  have hn : 0<n := mul_pos (by linarith only [hr₁]) (Real.rpow_pos_of_pos ht _)
  have hM : 0<M := add_pos hTop hn
  have hk : 0≤k := div_nonneg hn.le hM.le
  have hηK : 0≤(1+k)*η := mul_nonneg (by linarith only [hk]) hη₀
  have hs : 0<1-(1+k)*η/t := by
    rw [sub_pos,div_lt_iff₀ ht,one_mul]
    exact hSep
  have hα (i : Fin 3) : 0≤α i := by
    have hd : 0≤d := sub_nonneg.mpr hr₁
    have hb : 0≤β := by linarith only [hd,hβ]
    exact halfRayCoefficients_nonneg (mul_nonneg hb hd) hβ₁ (fun j =>
      (Finset.single_le_sum (s:=Finset.univ) (fun l _ => hu₀ l) (Finset.mem_univ j)).trans_eq hu) i
  have hw (i : Fin 4) : 0≤w i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hr.le
    · exact mul_nonneg (by linarith only [hr₁]) (hu₀ j)
  have hx (i : Fin 4) : t≤|x i| := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change t≤|2-t|
      rw [abs_of_nonneg (by linarith only [ht₁])]
      linarith only [ht₁]
    · change t≤|-t|
      rw [abs_neg,abs_of_pos ht]
  have hU : |U|≤η := by
    calc
      _ ≤ ∑ i,|u i*y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i,u i*η := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hu₀ i)]
        exact mul_le_mul_of_nonneg_left (hy₁ i) (hu₀ i)
      _ = _ := by rw [←Finset.sum_mul,hu,one_mul]
  have hv (i : Fin 4) : |v i|≤(1+k)*η := by
    have hKU := mul_le_mul_of_nonneg_left hU hk
    refine Fin.cases ?_ (fun j => ?_) i
    · change |-k*U|≤_
      rw [neg_mul,abs_neg,abs_mul,abs_of_nonneg hk]
      nlinarith only [hKU,hη₀]
    · change |y j-k*U|≤_
      have J := abs_sub (y j) (k*U)
      rw [abs_mul,abs_of_nonneg hk] at J
      linarith only [J,hy₁ j,hKU]
  let baseOut := ∑ i,α i*(y i)^2
  let baseIn := momentRayCurvature qC w x v 0
  change ρ*U^2≤L*baseOut-H*baseIn at curvatureBudget
  have nozero (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      (∀ i,1+s*y i≠0) ∧ (∀ i,x i+s*v i≠0) := by
    constructor
    · intro i he
      have J := (affineMoment_abs_bounds (x:=1) hs (hy₁ i)).1
      rw [he,abs_zero,abs_one] at J
      linarith only [J,hη]
    · intro i he
      obtain ⟨P,Q⟩ := affineMoment_separation ht hSep hs (hx i) (hv i)
      rw [he,abs_zero] at Q
      exact (P.trans_le Q).false
  have F : momentRayValue qC α (fun _ => 1) y 0-momentRayValue qC w x v 0+
      (momentRaySlope qC α (fun _ => 1) y 0-momentRaySlope qC w x v 0)+qC*(qC-1)*(ρ*U^2)/2≤
      momentRayValue qC α (fun _ => 1) y 1-momentRayValue qC w x v 1 := by
    by_cases hg : integrate
    · let changeCost := (2-qC)*η*baseOut+(Hraw-1)*baseIn
      have curve (s : ℝ) (hS : s∈Icc (0:ℝ) 1) :
          baseOut-baseIn-changeCost*s≤
            momentRayCurvature qC α (fun _ => 1) y s-momentRayCurvature qC w x v s := by
        have A₁ := momentRayCurvature_lower_linear_unit hq₂.le hη₀ hη hS hα hy₁
        have B₁ := momentRayCurvature_upper_linear_separated hq₂.le ht hηK hSep hS hw hx hv
        change (1-(2-qC)*η*s)*baseOut≤_ at A₁
        change _≤(1+s*(Hraw-1))*baseIn at B₁
        dsimp only [changeCost]
        linarith only [A₁,B₁]
      have J := momentRay_deficit_taylor_linear hq α (fun _ => 1) y w x v nozero curve
      have E : baseOut-baseIn-changeCost/3=L*baseOut-H*baseIn := by
        simp only [L,H,hg,if_true,changeCost]
        ring
      rw [E] at J
      have K := mul_le_mul_of_nonneg_left curvatureBudget
        (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le))
      linarith only [J,K]
    · apply momentRay_deficit_taylor hq α (fun _ => 1) y w x v nozero
      intro s hS
      have A₁ := momentRayCurvature_lower_unit hq₂.le hη hS hα hy₁
      have B₁ := momentRayCurvature_upper_separated hq₂.le ht hSep hS hw hx hv
      change (1+η)^(qC-2)*baseOut≤_ at A₁
      change _≤Hraw*baseIn at B₁
      simp only [L,H,hg,Bool.false_eq_true,if_false] at curvatureBudget
      linarith only [A₁,B₁,curvatureBudget]
  have V := halfRayOrigin_value (r:=r) (β:=β) (k:=k) (y:=y) hu
  have S := halfRayOrigin_slope (r:=r) (β:=β) (k:=k) (y:=y) hr hr₁ hu hy
  change momentRayValue qC α (fun _ => 1) y 0-momentRayValue qC w x v 0=1-halfBinaryCost r t at V
  change momentRaySlope qC α (fun _ => 1) y 0-momentRaySlope qC w x v 0=
    qC*(β*d-(1-halfBinaryCost r t)/2)*U at S
  rw [V,S] at F
  obtain ⟨lo,hi⟩ := critical_half_binary_slack hr hr₁ hr₂
  have P := halfRayOrigin_pay_slope (sub_nonneg.mpr hr₁) hβ lo hi (U:=U)
  have G : 0≤momentRayValue qC α (fun _ => 1) y 1-momentRayValue qC w x v 1 :=
    P.trans F
  unfold RayBudget
  change (∑ i,w i*moment qC ((signCenters (1+y 0) (1+y 1) (1+y 2) i-(2*t-1+2*k*U))/2))≤
    ∑ i,α i*moment qC (1+y i)
  simp_rw [halfRay_signed_displacements hy t k U]
  simpa only [momentRayValue,one_mul,x,v] using sub_nonneg.mp G



end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3500000

local notation "qC" => criticalQ

theorem critical_half_local_chart (integrate : Bool) {r β η upper : ℝ} {u y : Fin 3 → ℝ}
    (hr : 0<r) (hr₁ : r≤1/2) (hr₂ : 1/2-r≤1/25) (hβ : 2*(1/2-r)≤β)
    (hβ₁ : β*(1/2-r)≤1/2) (hη : η<1)
    (hu : ∑ i,u i=1) (hu₀ : ∀ i,0≤u i) (hu₁ : ∀ i,u i≤upper)
    (hy : ∑ i,y i=0) (hy₁ : ∀ i,|y i|≤η) :
    let d := (1:ℝ)/2-r
    let t := halfBinaryTail r
    let n := (1-r)*t^(qC-2)
    let M := r*(2-t)^(qC-2)+n
    let k := n/M
    let Hraw := (1-(1+k)*η/t)^(qC-2)
    let L := if integrate then 1-(2-qC)*η/3 else (1+η)^(qC-2)
    let H := if integrate then 1+(Hraw-1)/3 else Hraw
    let ρ := qC*β^2/(9*(qC-1))
    let a := (1:ℝ)/2-β*d/3
    let b := (1:ℝ)/2-β*d+n
    let c := n^2/M-ρ/L
    let A := halfTransverseDiag a b c (u 0) (u 2)
    let B := halfTransverseDiag a b c (u 1) (u 2)
    let C := halfTransverseOffDiag a b c (u 0) (u 1) (u 2)
    let T := halfTransverseTrace A B C
    let D := A*B-C^2
    (1+k)*η<t → 0<T → 0<D → (H-L)*n*upper≤L*(D/(3*T)) →
    RayBudget qC (halfRayWeights r u) (halfRayCoefficients r β u) (fun i => 1+y i)
      (2*t-1+2*k*(∑ i,u i*y i)) := by
  dsimp only
  let d : ℝ := 1/2-r
  let t := halfBinaryTail r
  let n := (1-r)*t^(qC-2)
  let top := r*(2-t)^(qC-2)
  let M := top+n
  let k := n/M
  let Hraw := (1-(1+k)*η/t)^(qC-2)
  let L := if integrate then 1-(2-qC)*η/3 else (1+η)^(qC-2)
  let H := if integrate then 1+(Hraw-1)/3 else Hraw
  let ρ := qC*β^2/(9*(qC-1))
  let a : ℝ := 1/2-β*d/3
  let b : ℝ := 1/2-β*d+n
  let c : ℝ := n^2/M-ρ/L
  let A := halfTransverseDiag a b c (u 0) (u 2)
  let B := halfTransverseDiag a b c (u 1) (u 2)
  let C := halfTransverseOffDiag a b c (u 0) (u 1) (u 2)
  let T := halfTransverseTrace A B C
  let D := A*B-C^2
  let eig := D/(3*T)
  let U := ∑ i,u i*y i
  let Y := ∑ i,(y i)^2
  let W := ∑ i,u i*(y i)^2
  let α := halfRayCoefficients r β u
  let w := halfRayWeights r u
  let x := halfRayBase t
  let v := halfRayDirection k U y
  intro hSep hT hD hPay
  change 2*d≤β at hβ
  change (1+k)*η<t at hSep
  change 0<T at hT
  change 0<D at hD
  change (H-L)*n*upper≤L*eig at hPay
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  obtain ⟨ht,ht₁,_⟩ := halfBinaryTail_balance hr hr₁
  change 0<t at ht
  change t≤1 at ht₁
  have hη₀ : 0≤η := (abs_nonneg _).trans (hy₁ 0)
  have hTop : 0<top := mul_pos hr (Real.rpow_pos_of_pos (by linarith only [ht₁]) _)
  have hn : 0<n := mul_pos (by linarith only [hr₁]) (Real.rpow_pos_of_pos ht _)
  have hM : 0<M := add_pos hTop hn
  have hk : 0≤k := div_nonneg hn.le hM.le
  have hηK : 0≤(1+k)*η := mul_nonneg (by linarith only [hk]) hη₀
  have hs : 0<1-(1+k)*η/t := by
    rw [sub_pos,div_lt_iff₀ ht,one_mul]
    exact hSep
  have hRaw : 1≤Hraw := by
    have J := Real.rpow_le_rpow_of_nonpos hs
      (by linarith only [div_nonneg hηK ht.le] : 1-(1+k)*η/t≤1) (sub_nonpos.mpr hq₂.le)
    simpa only [Real.one_rpow,Hraw] using J
  have hL : 0<L := by
    dsimp only [L]
    split
    · have J := mul_le_mul_of_nonneg_right (show 2-qC≤1 by linarith only [hq]) hη₀
      linarith only [J,hη]
    · exact Real.rpow_pos_of_pos (by linarith only [hη₀]) _
  have hHL : L≤H := by
    by_cases hg : integrate
    · simp only [L,H,hg,if_true]
      have J := mul_nonneg (show 0≤2-qC by linarith only [hq₂]) hη₀
      linarith only [J,hRaw]
    · simp only [L,H,hg,if_false]
      have J := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num)
        (show 1≤1+η by linarith only [hη₀]) (sub_nonpos.mpr hq₂.le)
      rw [Real.one_rpow] at J
      exact J.trans hRaw
  have hI : momentRayCurvature qC w x v 0=n*W-(n^2/M)*U^2 :=
    halfRayInnerCurvature_zero hr hr₁ ht ht₁ hu
  have hIupper : momentRayCurvature qC w x v 0≤n*upper*Y := by
    rw [hI]
    have Wupper : W≤upper*Y := by
      dsimp only [W,Y]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hu₁ i) (sq_nonneg _))
    have J := mul_le_mul_of_nonneg_left Wupper hn.le
    have K := mul_nonneg (div_nonneg (sq_nonneg n) hM.le) (sq_nonneg U)
    linarith only [J,K]
  have hO : (∑ i,α i*(y i)^2)=a*Y-(1/2-β*d)*W := by
    dsimp only [Y,W]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [α,halfRayCoefficients,a,d]; ring)
  have hMat : eig*Y≤a*Y-b*W+c*U^2 := by
    have s := hy
    rw [Fin.sum_univ_three] at s
    have e : y 2= -y 0-y 1 := by linarith only [s]
    have J := halfTransverse_lower_of_trace_det (A:=A) (B:=B) (C:=C) hT hD (y 0) (y 1)
    change eig*(y 0^2+y 1^2+(-y 0-y 1)^2)≤A*y 0^2+2*C*y 0*y 1+B*y 1^2 at J
    rw [←halfTransverse_in_coordinates a b c (u 0) (u 1) (u 2) (y 0) (y 1)] at J
    dsimp only [Y,U,W]
    simp only [Fin.sum_univ_three,e]
    exact J
  let baseOut := ∑ i,α i*(y i)^2
  let baseIn := momentRayCurvature qC w x v 0
  have curvatureBudget : ρ*U^2≤L*baseOut-H*baseIn := by
    have E : L*(a*Y-(1/2-β*d)*W)-H*momentRayCurvature qC w x v 0=
        L*(a*Y-b*W+c*U^2)+ρ*U^2-(H-L)*momentRayCurvature qC w x v 0 := by
      rw [hI]
      dsimp only [b,c]
      have K : L*(ρ/L)=ρ := by rw [mul_comm,div_mul_cancel₀ _ hL.ne']
      linear_combination U^2*K
    have P := mul_le_mul_of_nonneg_left hMat hL.le
    have Q := mul_le_mul_of_nonneg_left hIupper (sub_nonneg.mpr hHL)
    have hY : 0≤Y := Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
    have S := mul_le_mul_of_nonneg_right hPay hY
    change _≤L*(∑ i,α i*(y i)^2)-H*momentRayCurvature qC w x v 0
    rw [hO]
    linarith only [E,P,Q,S]
  exact critical_half_local_chart_of_curvature integrate hr hr₁ hr₂ hβ hβ₁ hη
    hu hu₀ hy hy₁ hSep curvatureBudget


end HlawkaSchatten.Threshold
end

section
open Set
open scoped Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_strictConvex {q : ℝ} (hq : 1 < q) : StrictConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ hab s t hs ht hst
  simp only [smul_eq_mul,moment]
  have hnorm : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul,abs_of_pos hs,abs_of_pos ht] using abs_add_le (s*a) (t*b)
  by_cases he : |a|=|b|
  · obtain heq | hop := abs_eq_abs.mp he
    · exact (hab heq).elim
    have ha : a≠0 := by
      rintro rfl
      exfalso
      apply hab
      linarith only [hop]
    have hc : |s-t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hr : |s*a+t*b| < |a| := by
      rw [show b = -a by linarith only [hop],show s*a+t*(-a)=(s-t)*a by ring,abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.mpr ha) hc
    calc
      _ < |a|^q := Real.rpow_lt_rpow (abs_nonneg _) hr (zero_lt_one.trans hq)
      _ = _ := by rw [← he,←add_mul,hst,one_mul]
  · exact (Real.rpow_le_rpow (abs_nonneg _) hnorm (zero_le_one.trans hq.le)).trans_lt
      ((strictConvexOn_rpow hq).2 (show |a|∈Ici 0 from abs_nonneg a) (show |b|∈Ici 0 from abs_nonneg b)
        he hs ht hst)

theorem paired_mean_strict {q a b m : ℝ} (hq : 1 < q) (ham : a<m) (hmb : m<b) :
    moment q m + moment q (a+b-m) < moment q a + moment q b := by
  have hab : 0 < b-a := sub_pos.mpr (ham.trans hmb)
  let t := (m-a)/(b-a)
  have h0 : 0 < t := div_pos (sub_pos.mpr ham) hab
  have h1 : t < 1 := (div_lt_one hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_strictConvex hq).2 (mem_univ a) (mem_univ b) (ham.trans hmb).ne
    (sub_pos.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_strictConvex hq).2 (mem_univ a) (mem_univ b) (ham.trans hmb).ne
    h0 (sub_pos.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,ha] at hC
  simp only [smul_eq_mul,hb] at hD
  linarith only [hC,hD]

theorem signedMoment_strictMono {q : ℝ} (hq : 1 < q) : StrictMono (signedMoment q) := by
  intro a b hab
  have hp : 0<q-1 := sub_pos.mpr hq
  unfold signedMoment
  by_cases ha : 0≤a
  · rw [if_pos ha,if_pos (ha.trans hab.le)]
    exact Real.rpow_lt_rpow ha hab hp
  by_cases hb : 0≤b
  · rw [if_neg ha,if_pos hb]
    exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (lt_of_not_ge ha)) _)).trans_le
      (Real.rpow_nonneg hb _)
  · rw [if_neg ha,if_neg hb]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr (le_of_not_ge hb)) (neg_lt_neg hab) hp)

noncomputable def halfRayMoment (q w1 w2 w3 a b c m : ℝ) : ℝ :=
  (1/2)*moment q m + w1*moment q (b+c-m) + w2*moment q (a+c-m) + w3*moment q (a+b-m)

noncomputable def halfRayBudget (q w1 w2 w3 a b c : ℝ) : ℝ :=
  w1*(moment q b+moment q c)+w2*(moment q a+moment q c)+w3*(moment q a+moment q b)

private theorem hasDerivAt_halfRayMoment {q w1 w2 w3 a b c m : ℝ} (hq : 1<q) :
    HasDerivAt (halfRayMoment q w1 w2 w3 a b c)
      (q*((1/2)*signedMoment q m-w1*signedMoment q (b+c-m)-w2*signedMoment q (a+c-m)-
        w3*signedMoment q (a+b-m))) m := by
  have h (d : ℝ) : HasDerivAt (fun t => moment q (d-t)) (-1*(q*signedMoment q (d-m))) m := by
    have hD : HasDerivAt (fun t : ℝ => d-t) (-1) m := by
      convert (hasDerivAt_const (x:=m) d).sub (hasDerivAt_id m) using 1 <;>
        first | rfl | (funext v; rfl) | norm_num
    have H := (hasDerivAt_moment hq (d-m)).comp m hD
    change HasDerivAt (fun t : ℝ => moment q (d-t)) ((q*signedMoment q (d-m))*(-1)) m at H
    rw [mul_comm] at H
    exact H
  have h₀ := (hasDerivAt_moment hq m).const_mul (1/2)
  convert ((h₀.add ((h (b+c)).const_mul w1)).add ((h (a+c)).const_mul w2)).add
    ((h (a+b)).const_mul w3) using 1
  <;> first | rfl | ring

private theorem strict_improvement_of_derivative {f : ℝ → ℝ} {m s : ℝ}
    (h : HasDerivAt f s m) (hs : s≠0) : ∃ t, f t < f m := by
  by_contra! e
  exact hs ((show IsLocalMin f m from Filter.Eventually.of_forall e).hasDerivAt_eq_zero h)

private theorem half_strict_ordered {q w1 w2 w3 a b c : ℝ}
    (hq : 1<q) (hw1 : 0<w1) (hw2 : 0<w2) (hw3 : 0<w3) (hs : w1+w2+w3=1/2)
    (hab : a≤b) (hbc : b≤c) (hac : a<c) :
    ∃ m, halfRayMoment q w1 w2 w3 a b c m < halfRayBudget q w1 w2 w3 a b c := by
  have h1 : b+c-b=c := by ring
  have h3 : a+b-b=a := by ring
  rcases hab.lt_or_eq with hl | hl
  · rcases hbc.lt_or_eq with hr | hr
    · refine ⟨b,?_⟩
      unfold halfRayMoment halfRayBudget
      rw [h1,h3,←hs]
      have h := mul_lt_mul_of_pos_left (paired_mean_strict hq hl hr) hw2
      linarith only [h]
    · subst c
      have hValue : halfRayMoment q w1 w2 w3 a b b b = halfRayBudget q w1 w2 w3 a b b := by
        unfold halfRayBudget halfRayMoment
        rw [show b+b-b=b by ring,show a+b-b=a by ring,←hs]
        ring
      have hD := hasDerivAt_halfRayMoment (w1:=w1) (w2:=w2) (w3:=w3) (a:=a) (b:=b) (c:=b) (m:=b) hq
      rw [show b+b-b=b by ring,show a+b-b=a by ring,←hs,
          show (w1+w2+w3)*signedMoment q b-w1*signedMoment q b-w2*signedMoment q a-w3*signedMoment q a =
            (w2+w3)*(signedMoment q b-signedMoment q a) by ring] at hD
      obtain ⟨m,hm⟩ := strict_improvement_of_derivative hD
        (mul_ne_zero (zero_lt_one.trans hq).ne' (mul_ne_zero (add_pos hw2 hw3).ne'
          (sub_pos.mpr (signedMoment_strictMono hq hl)).ne'))
      exact ⟨m,hm.trans_eq hValue⟩
  · subst b
    have hValue : halfRayMoment q w1 w2 w3 a a c a = halfRayBudget q w1 w2 w3 a a c := by
      unfold halfRayBudget halfRayMoment
      rw [show a+c-a=c by ring,show a+a-a=a by ring,←hs]
      ring
    have hD := hasDerivAt_halfRayMoment (w1:=w1) (w2:=w2) (w3:=w3) (a:=a) (b:=a) (c:=c) (m:=a) hq
    rw [show a+c-a=c by ring,show a+a-a=a by ring,←hs,
        show (w1+w2+w3)*signedMoment q a-w1*signedMoment q c-w2*signedMoment q c-w3*signedMoment q a =
          (w1+w2)*(signedMoment q a-signedMoment q c) by ring] at hD
    obtain ⟨m,hm⟩ := strict_improvement_of_derivative hD
      (mul_ne_zero (zero_lt_one.trans hq).ne' (mul_ne_zero (add_pos hw1 hw2).ne'
        (sub_neg.mpr (signedMoment_strictMono hq hac)).ne))
    exact ⟨m,hm.trans_eq hValue⟩

theorem half_weight_strict_off_diagonal {q w1 w2 w3 a b c : ℝ} (hq : 1<q)
    (hw1 : 0<w1) (hw2 : 0<w2) (hw3 : 0<w3) (hs : w1+w2+w3=1/2)
    (hne : ¬(a=b ∧ b=c)) :
    ∃ m, halfRayMoment q w1 w2 w3 a b c m < halfRayBudget q w1 w2 w3 a b c := by
  have hS (x y z : ℝ) (h : x+y+z=w1+w2+w3) : x+y+z=1/2 := h.trans hs
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact half_strict_ordered hq hw1 hw2 hw3 hs hab hbc
        (by by_contra! h; exact hne ⟨le_antisymm hab (hbc.trans h),le_antisymm hbc (h.trans hab)⟩)
    · rcases le_total a c with hac | hca
      · obtain ⟨m,hm⟩ := half_strict_ordered hq hw1 hw3 hw2 (hS _ _ _ (by ring)) hac hcb
          (by by_contra! h; exact hne ⟨le_antisymm hab h,le_antisymm (h.trans hac) hcb⟩)
        exact ⟨m,by simpa [halfRayMoment,halfRayBudget,add_comm,add_left_comm,add_assoc] using hm⟩
      · obtain ⟨m,hm⟩ := half_strict_ordered hq hw3 hw1 hw2 (hS _ _ _ (by ring)) hca hab
          (by by_contra! h; exact hne ⟨le_antisymm hab (h.trans hca),le_antisymm h hcb⟩)
        exact ⟨m,by simpa [halfRayMoment,halfRayBudget,add_comm,add_left_comm,add_assoc] using hm⟩
  · rcases le_total a c with hac | hca
    · obtain ⟨m,hm⟩ := half_strict_ordered hq hw2 hw1 hw3 (hS _ _ _ (by ring)) hba hac
        (by by_contra! h; exact hne ⟨le_antisymm (hac.trans h) hba,le_antisymm (hba.trans hac) h⟩)
      exact ⟨m,by simpa [halfRayMoment,halfRayBudget,add_comm,add_left_comm,add_assoc] using hm⟩
    · rcases le_total b c with hbc | hcb
      · obtain ⟨m,hm⟩ := half_strict_ordered hq hw2 hw3 hw1 (hS _ _ _ (by ring)) hbc hca
          (by by_contra! h; exact hne ⟨le_antisymm h hba,le_antisymm hbc (hca.trans h)⟩)
        exact ⟨m,by simpa [halfRayMoment,halfRayBudget,add_comm,add_left_comm,add_assoc] using hm⟩
      · obtain ⟨m,hm⟩ := half_strict_ordered hq hw3 hw2 hw1 (hS _ _ _ (by ring)) hcb hba
          (by by_contra! h; exact hne ⟨le_antisymm (h.trans hcb) hba,le_antisymm (hba.trans h) hcb⟩)
        exact ⟨m,by simpa [halfRayMoment,halfRayBudget,add_comm,add_left_comm,add_assoc] using hm⟩


end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

local notation "qC" => criticalQ

private theorem half_tail_at_boundary : halfBinaryTail (1/2)=1 := by
  unfold halfBinaryTail
  rw [show (1-(1/2:ℝ))/(1/2)=1 by norm_num,Real.one_rpow]
  norm_num

private theorem half_tail_continuous : ContinuousAt halfBinaryTail (1/2) := by
  let s := fun r : ℝ => (1-r)/r
  have hs : ContinuousAt s (1/2) := by
    dsimp [s]
    fun_prop (disch := norm_num)
  have hval : s (1/2)=1 := by norm_num [s]
  have hp : ContinuousAt (fun r => s r ^ (1/(qC-1))) (1/2) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by rw [hval]; exact one_ne_zero))).comp hs
  unfold halfBinaryTail
  exact continuousAt_const.div (continuousAt_const.add hp) (by
    change 1 + s (1/2) ^ (1/(qC-1)) ≠ 0
    rw [hval,Real.one_rpow]
    norm_num)

/-- The transverse certificate has strictly positive determinant at every positive half-face weight. -/
theorem half_transverse_boundary {u : Fin 3 → ℝ}
    (hu : ∑ i,u i=1) (hpos : ∀ i,0<u i) :
    let A := halfTransverseDiag (1/2) 1 (1/4) (u 0) (u 2)
    let B := halfTransverseDiag (1/2) 1 (1/4) (u 1) (u 2)
    let C := halfTransverseOffDiag (1/2) 1 (1/4) (u 0) (u 1) (u 2)
    0<halfTransverseTrace A B C ∧ 0<A*B-C^2 := by
  rw [Fin.sum_univ_three] at hu
  dsimp only
  rw [halfTransverse_trace_formula hu,halfTransverse_det_formula hu]
  constructor
  · have hp : 0<(u 0)^2+(u 1)^2+(u 2)^2 :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (pow_pos (hpos 0) _) (sq_nonneg _)) (sq_nonneg _)
    have he := congrArg (fun r : ℝ => r^2) hu
    change (u 0+u 1+u 2)^2=(1:ℝ)^2 at he
    nlinarith only [he,hp]
  · have hp := mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
    nlinarith only [hp]

private abbrev HalfParameters := (ℝ × (Fin 3 → ℝ)) × ℝ

/-- Near the half-face parameters, a single transverse neighborhood works for every normalized ray. -/
theorem half_near_diagonal_eventually {u₀ : Fin 3 → ℝ}
    (hu₀ : ∑ i,u₀ i=1) (hpos₀ : ∀ i,0<u₀ i) :
    ∀ᶠ p : HalfParameters in 𝓝 ((1/2,u₀),0),
      let r := p.1.1
      let u := p.1.2
      let η := p.2
      let β := 2*(1/2-r)
      r≤1/2 → (∑ i,u i=1) → (∀ i,0≤u i) → ∀ y : Fin 3 → ℝ,
        (∑ i,y i=0) → (∀ i,|y i|≤η) →
        ∃ h, RayBudget qC (halfRayWeights r u) (halfRayCoefficients r β u) (fun i => 1+y i) h := by
  let z : HalfParameters := ((1/2,u₀),0)
  let r (p : HalfParameters) := p.1.1
  let u (p : HalfParameters) := p.1.2
  let η (p : HalfParameters) := p.2
  let d (p : HalfParameters) := 1/2-r p
  let β (p : HalfParameters) := 2*d p
  let t (p : HalfParameters) := halfBinaryTail (r p)
  let n (p : HalfParameters) := (1-r p)*(t p)^(qC-2)
  let M (p : HalfParameters) := (r p)*(2-t p)^(qC-2)+n p
  let k (p : HalfParameters) := n p/M p
  let L (p : HalfParameters) := (1+η p)^(qC-2)
  let H (p : HalfParameters) := (1-(1+k p)*η p/t p)^(qC-2)
  let ρ (p : HalfParameters) := qC*(β p)^2/(9*(qC-1))
  let a (p : HalfParameters) := 1/2-β p*d p/3
  let b (p : HalfParameters) := 1/2-β p*d p+n p
  let c (p : HalfParameters) := (n p)^2/M p-ρ p/L p
  let A (p : HalfParameters) := halfTransverseDiag (a p) (b p) (c p) (u p 0) (u p 2)
  let B (p : HalfParameters) := halfTransverseDiag (a p) (b p) (c p) (u p 1) (u p 2)
  let C (p : HalfParameters) := halfTransverseOffDiag (a p) (b p) (c p) (u p 0) (u p 1) (u p 2)
  let T (p : HalfParameters) := halfTransverseTrace (A p) (B p) (C p)
  let D (p : HalfParameters) := A p*B p-(C p)^2
  have ht0 : t z=1 := half_tail_at_boundary
  have hn0 : n z=1/2 := by unfold n; rw [ht0,Real.one_rpow]; norm_num [r,z]
  have hM0 : M z=1 := by unfold M; rw [ht0,hn0,show (2:ℝ)-1=1 by norm_num,Real.one_rpow]; norm_num [r,z]
  have hL0 : L z=1 := by norm_num [L,z,η,Real.one_rpow]
  have hH0 : H z=1 := by norm_num [H,z,η,Real.one_rpow]
  have ha0 : a z=1/2 := by norm_num [a,β,d,z,r]
  have hb0 : b z=1 := by norm_num [b,β,d,z,r,hn0]
  have hc0 : c z=1/4 := by norm_num [c,ρ,β,d,z,r,hn0,hM0,hL0]
  have hTD : 0<T z ∧ 0<D z := by
    unfold T D A B C
    rw [ha0,hb0,hc0]
    exact half_transverse_boundary hu₀ hpos₀
  have hq : 1<qC := criticalQ_between_one_two.1
  have hContR : ContinuousAt r z := by dsimp [r]; fun_prop
  have hContEta : ContinuousAt η z := by dsimp [η]; fun_prop
  have hContU (i : Fin 3) : ContinuousAt (fun p => u p i) z := by dsimp [u]; fun_prop
  have hContD0 : ContinuousAt d z := continuousAt_const.sub hContR
  have hContBeta : ContinuousAt β z := continuousAt_const.mul hContD0
  have hContT0 : ContinuousAt t z :=
    (show ContinuousAt halfBinaryTail (r z) from half_tail_continuous).comp hContR
  have htP : ContinuousAt (fun p => (t p)^(qC-2)) z :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by rw [ht0]; exact one_ne_zero))).comp hContT0
  have htopP : ContinuousAt (fun p => (2-t p)^(qC-2)) z :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by rw [ht0]; norm_num))).comp
      (continuousAt_const.sub hContT0)
  have hContN : ContinuousAt n z := (continuousAt_const.sub hContR).mul htP
  have hContM : ContinuousAt M z := (hContR.mul htopP).add hContN
  have hContK : ContinuousAt k z := hContN.div hContM (by rw [hM0]; exact one_ne_zero)
  have hContL : ContinuousAt L z :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num [η,z]))).comp (continuousAt_const.add hContEta)
  have hSepBase : ContinuousAt (fun p => (1+k p)*η p/t p) z :=
    ((continuousAt_const.add hContK).mul hContEta).div hContT0 (by rw [ht0]; exact one_ne_zero)
  have hContH : ContinuousAt H z :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num [η,z]))).comp (continuousAt_const.sub hSepBase)
  have hContRho : ContinuousAt ρ z := (continuousAt_const.mul (hContBeta.pow 2)).div continuousAt_const
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hq.ne'))
  have hContA0 : ContinuousAt a z := continuousAt_const.sub ((hContBeta.mul hContD0).div_const 3)
  have hContB0 : ContinuousAt b z := (continuousAt_const.sub (hContBeta.mul hContD0)).add hContN
  have hContC0 : ContinuousAt c z :=
    ((hContN.pow 2).div hContM (by rw [hM0]; exact one_ne_zero)).sub
      (hContRho.div hContL (by rw [hL0]; exact one_ne_zero))
  have hContA : ContinuousAt A z := by dsimp [A,halfTransverseDiag]; fun_prop
  have hContB : ContinuousAt B z := by dsimp [B,halfTransverseDiag]; fun_prop
  have hContC : ContinuousAt C z := by dsimp [C,halfTransverseOffDiag]; fun_prop
  have hContT : ContinuousAt T z := by dsimp [T,halfTransverseTrace]; fun_prop
  have hContD : ContinuousAt D z := by dsimp [D]; fun_prop
  have hleft : ContinuousAt (fun p => (H p-L p)*n p) z := (hContH.sub hContL).mul hContN
  have hright : ContinuousAt (fun p => L p*(D p/(3*T p))) z :=
    hContL.mul (hContD.div (continuousAt_const.mul hContT) (mul_pos (by norm_num) hTD.1).ne')
  have hcst (v : ℝ) : ContinuousAt (fun _ : HalfParameters => v) z := continuousAt_const
  have hrNear := (hcst (23/50)).eventually_lt hContR (by norm_num [r,z])
  have hηNear := hContEta.eventually_lt (hcst 1) (by norm_num [η,z])
  have hsep := (((hcst 1).add hContK).mul hContEta).eventually_lt hContT0 (by rw [ht0]; simp [η,z])
  have hT := (hcst 0).eventually_lt hContT hTD.1
  have hD := (hcst 0).eventually_lt hContD hTD.2
  have hpay := hleft.eventually_lt hright (by
    rw [hH0,hL0,sub_self,zero_mul,one_mul]
    exact div_pos hTD.2 (mul_pos (by norm_num) hTD.1))
  change ∀ᶠ p in 𝓝 z, _
  filter_upwards [hrNear,hηNear,hsep,hT,hD,hpay] with p hR hη hSep hTrace hDet hPay
  dsimp only
  intro hR' hu hU y hy hyη
  have hR0 : 0<p.1.1 := by change 23/50<p.1.1 at hR; linarith only [hR]
  have hd : 0≤1/2-p.1.1 := sub_nonneg.mpr hR'
  have hd' : 1/2-p.1.1≤1/25 := by change 23/50<p.1.1 at hR; linarith only [hR]
  have hb : (2*(1/2-p.1.1))*(1/2-p.1.1)≤1/2 := by
    nlinarith only [mul_le_mul hd' hd' hd (by norm_num : (0:ℝ)≤1/25)]
  have hU' (i : Fin 3) : p.1.2 i≤1 :=
    (Finset.single_le_sum (s:=Finset.univ) (fun j _ => hU j) (Finset.mem_univ i)).trans_eq hu
  refine ⟨_,critical_half_local_chart false hR0 hR' hd' le_rfl hb hη hu hU hU' hy hyη hSep hTrace hDet ?_⟩
  change (H p-L p)*n p*1 ≤ L p*(D p/(3*T p))
  rw [mul_one]
  exact hPay.le


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem half_ray_rescale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {δ : ℝ} (hδ : δ<1)
    (hx : ∀ i,1-δ≤x i ∧ x i≤1)
    (near : ∀ y : Fin 3 → ℝ, (∑ i,y i)=0 → (∀ i,|y i|≤δ/(1-δ)) →
      ∃ h, RayBudget q w a (fun i => 1+y i) h) :
    ∃ h, RayBudget q w a x h := by
  let m := (∑ i,x i)/3
  let y := fun i => (x i-m)/m
  have hm₀ : 1-δ≤m := by
    simp only [m,Fin.sum_univ_three]
    linarith only [(hx 0).1,(hx 1).1,(hx 2).1]
  have hm₁ : m≤1 := by
    simp only [m,Fin.sum_univ_three]
    linarith only [(hx 0).2,(hx 1).2,(hx 2).2]
  have hm : 0<m := (sub_pos.mpr hδ).trans_le hm₀
  have δnonneg : 0≤δ := by linarith only [(hx 0).1,(hx 0).2]
  have hy : ∑ i,y i=0 := by
    simp only [y,←Finset.sum_div,Finset.sum_sub_distrib,Fin.sum_univ_three,m]
    ring
  have hy₁ (i : Fin 3) : |y i|≤δ/(1-δ) := by
    have H : |x i-m|≤δ := by
      rw [abs_le]
      constructor <;> linarith only [(hx i).1,(hx i).2,hm₀,hm₁]
    change |(x i-m)/m|≤_
    rw [abs_div,abs_of_pos hm]
    exact (div_le_div_of_nonneg_right H hm.le).trans (div_le_div_of_nonneg_left δnonneg (sub_pos.mpr hδ) hm₀)
  obtain ⟨h,hBudget⟩ := near y hy hy₁
  have eq : (m • fun i => 1+y i)=x := by
    funext i
    change m*(1+(x i-m)/m)=x i
    field_simp [hm.ne'] <;> ring
  exact ⟨m*h,eq ▸ hBudget.scale m⟩

theorem rayPoint_mem_same_interval {a b x y : ℝ} {main : Fin 3}
    (hA : a≤1) (hB : 1≤b) (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b) (i : Fin 3) :
    a≤rayPoint main x y i ∧ rayPoint main x y i≤b := by
  fin_cases main <;> fin_cases i <;> first
    | exact ⟨hA,hB⟩
    | exact hx
    | exact hy

end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

local notation "qC" => criticalQ

private abbrev HalfWeight := ℝ × (Fin 3 → ℝ)
private abbrev HalfQuery := HalfWeight × (Fin 3 → ℝ)

private noncomputable def shellCoefficients (p : HalfWeight) : Fin 3 → ℝ :=
  halfRayCoefficients p.1 (2*(1/2-p.1)) p.2

private noncomputable def shellCost (p : HalfQuery) (h : ℝ) : ℝ :=
  ∑ i, halfRayWeights p.1.1 p.1.2 i * moment qC ((signCenters (p.2 0) (p.2 1) (p.2 2) i-h)/2)

private noncomputable def shellBudget (p : HalfQuery) : ℝ :=
  ∑ i, shellCoefficients p.1 i * moment qC (p.2 i)

private def halfShellGood (p : HalfQuery) : Prop :=
  p.1.1≤1/2 → (∑ i,p.1.2 i=1) → (∀ i,0≤p.1.2 i) → (∀ i,p.2 i≤1) →
    ∃ h, RayBudget qC (halfRayWeights p.1.1 p.1.2) (shellCoefficients p.1) p.2 h

private theorem halfShell_off_diagonal {u x : Fin 3 → ℝ}
    (hu : ∑ i,u i=1) (hpos : ∀ i,0<u i) (hx : ¬(x 0=x 1 ∧ x 1=x 2)) :
    ∀ᶠ p in 𝓝 (((1/2,u),x) : HalfQuery), halfShellGood p := by
  rw [Fin.sum_univ_three] at hu
  let w1 := u 0/2
  let w2 := u 1/2
  let w3 := u 2/2
  have hw1 : 0<w1 := div_pos (hpos 0) (by norm_num)
  have hw2 : 0<w2 := div_pos (hpos 1) (by norm_num)
  have hw3 : 0<w3 := div_pos (hpos 2) (by norm_num)
  have hw : w1+w2+w3=1/2 := by dsimp [w1,w2,w3]; linarith only [hu]
  obtain ⟨m,hm⟩ := half_weight_strict_off_diagonal criticalQ_between_one_two.1 hw1 hw2 hw3 hw hx
  let h := x 0+x 1+x 2-2*m
  let z : HalfQuery := ((1/2,u),x)
  have hRow (i : Fin 4) : moment qC ((signCenters (x 0) (x 1) (x 2) i-h)/2) =
      (![moment qC m,moment qC (x 1+x 2-m),moment qC (x 0+x 2-m),moment qC (x 0+x 1-m)] : Fin 4 → ℝ) i := by
    fin_cases i
    · congr 1 <;> simp [signCenters,h] <;> ring
    · change moment qC ((x 0-x 1-x 2-h)/2)=moment qC (x 1+x 2-m)
      rw [show (x 0-x 1-x 2-h)/2= -(x 1+x 2-m) by dsimp [h]; ring,moment_even]
    · change moment qC ((-x 0+x 1-x 2-h)/2)=moment qC (x 0+x 2-m)
      rw [show (-x 0+x 1-x 2-h)/2= -(x 0+x 2-m) by dsimp [h]; ring,moment_even]
    · change moment qC ((-x 0-x 1+x 2-h)/2)=moment qC (x 0+x 1-m)
      rw [show (-x 0-x 1+x 2-h)/2= -(x 0+x 1-m) by dsimp [h]; ring,moment_even]
  have hValue : shellCost z h = halfRayMoment qC w1 w2 w3 (x 0) (x 1) (x 2) m := by
    unfold shellCost
    change (∑ i, halfRayWeights (1/2) u i * moment qC ((signCenters (x 0) (x 1) (x 2) i-h)/2)) = _
    simp_rw [hRow]
    rw [Fin.sum_univ_four]
    change (1/2)*moment qC m+(1-1/2)*u 0*moment qC (x 1+x 2-m)+
      (1-1/2)*u 1*moment qC (x 0+x 2-m)+(1-1/2)*u 2*moment qC (x 0+x 1-m)=_
    unfold halfRayMoment w1 w2 w3
    ring
  have hBudget : shellBudget z = halfRayBudget qC w1 w2 w3 (x 0) (x 1) (x 2) := by
    unfold shellBudget
    change (∑ i, halfRayCoefficients (1/2) (2*(1/2-1/2)) u i * moment qC (x i)) = _
    simp [Fin.sum_univ_three,halfRayCoefficients,halfRayBudget,w1,w2,w3]
    have h0 := congrArg (fun a : ℝ => a*moment qC (x 0)/2) hu
    have h1 := congrArg (fun a : ℝ => a*moment qC (x 1)/2) hu
    have h2 := congrArg (fun a : ℝ => a*moment qC (x 2)/2) hu
    linarith only [h0,h1,h2]
  have hmCont : Continuous (moment qC) := by
    unfold moment
    exact (Real.continuous_rpow_const (zero_lt_one.trans criticalQ_between_one_two.1).le).comp continuous_abs
  have hCostCont : Continuous (fun p => shellCost p h) := by
    unfold shellCost
    simp_rw [Fin.sum_univ_four]
    change Continuous (fun p : HalfQuery =>
      p.1.1*moment qC ((p.2 0+p.2 1+p.2 2-h)/2)+
      (1-p.1.1)*p.1.2 0*moment qC ((p.2 0-p.2 1-p.2 2-h)/2)+
      (1-p.1.1)*p.1.2 1*moment qC ((-p.2 0+p.2 1-p.2 2-h)/2)+
      (1-p.1.1)*p.1.2 2*moment qC ((-p.2 0-p.2 1+p.2 2-h)/2))
    fun_prop
  have hBudgetCont : Continuous shellBudget := by
    unfold shellBudget
    simp_rw [Fin.sum_univ_three]
    simp only [shellCoefficients,halfRayCoefficients]
    fun_prop
  have hs : shellCost z h < shellBudget z := by rwa [hValue,hBudget]
  filter_upwards [hCostCont.continuousAt.eventually_lt hBudgetCont.continuousAt hs] with p hp
  exact fun _ _ _ _ => ⟨h,hp.le⟩

private theorem halfShell_diagonal {u : Fin 3 → ℝ} (hu : ∑ i,u i=1) (hpos : ∀ i,0<u i) :
    ∀ᶠ p in 𝓝 (((1/2,u),fun _ => 1) : HalfQuery), halfShellGood p := by
  obtain ⟨ε,hε,hLocal⟩ := Metric.eventually_nhds_iff.mp (half_near_diagonal_eventually hu hpos)
  let η := ε/2
  have hη : 0<η := by dsimp [η]; positivity
  let δ : ℝ := min (1/2) (η/2)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ₂ : δ≤1/2 := min_le_left _ _
  have hδ₄ : δ≤η/2 := min_le_right _ _
  have hScale : δ/(1-δ)≤η := (div_le_iff₀ (by linarith only [hδ₂])).mpr (by
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤1-δ by linarith only [hδ₂]) hη.le
    linarith only [h,hδ₄])
  let z : HalfQuery := ((1/2,u),fun _ => 1)
  have hclose : ∀ᶠ p : HalfQuery in 𝓝 z, dist p z < ε := Metric.ball_mem_nhds z hε
  have hCoord (i : Fin 3) : ∀ᶠ p : HalfQuery in 𝓝 z, 1-δ<p.2 i := by
    have hf : ContinuousAt (fun _ : HalfQuery => 1-δ) z := continuousAt_const
    have hg : ContinuousAt (fun p : HalfQuery => p.2 i) z := by fun_prop
    exact hf.eventually_lt hg (by change 1-δ<1; linarith only [hδ])
  filter_upwards [hclose,eventually_all.mpr hCoord] with p hp hRay
  have hh : dist (p.1,η) ((1/2,u),0) < ε := by
    rw [Prod.dist_eq,max_lt_iff] at hp ⊢
    refine ⟨hp.1,?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_pos hη]
    dsimp [η]
    linarith only [hε]
  have hN := hLocal hh
  intro hr hsum hU hx
  apply half_ray_rescale (show δ<1 by linarith only [hδ₂]) (fun i => ⟨(hRay i).le,hx i⟩)
  intro y hy hsmall
  exact hN hr hsum hU y hy (fun i => (hsmall i).trans hScale)

private def halfNormalized : Set (Fin 3 → ℝ) :=
  Icc (fun _ => -1) (fun _ => 1) ∩ ⋃ i : Fin 3, {x | x i=1}

private theorem halfNormalized_compact : IsCompact halfNormalized :=
  isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i) continuous_const)

private theorem halfShell_point {u x : Fin 3 → ℝ}
    (hu : ∑ i,u i=1) (hpos : ∀ i,0<u i) (hx : x∈halfNormalized) :
    (((1/2,u),x) : HalfQuery) ∈ interior {p | halfShellGood p} := by
  apply mem_interior_iff_mem_nhds.mpr
  by_cases he : x 0=x 1 ∧ x 1=x 2
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx.2
    have hEq (i : Fin 3) : x i=x 0 := by
      fin_cases i
      · rfl
      · exact he.1.symm
      · exact (he.1.trans he.2).symm
    have hh : x=(fun _ => 1) := by
      funext i
      change x j=1 at hj
      exact (hEq i).trans ((hEq j).symm.trans hj)
    rw [hh]
    exact halfShell_diagonal hu hpos
  · exact halfShell_off_diagonal hu hpos he

/-- If the three normalized smaller weights stay positive, a whole shell next to the half face obeys the critical budget. -/
theorem half_scalar_shell {θ : ℝ} (hθ : 0<θ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/25 ∧ ∀ (r : ℝ) (u : Fin 3 → ℝ),
      1/2-δ≤r → r≤1/2 → (∑ i,u i=1) → (∀ i,θ≤u i) →
      ScalarBudget qC (halfRayWeights r u) 1 := by
  let us : Set (Fin 3 → ℝ) := Icc (fun _ => θ) (fun _ => 1) ∩ {u | ∑ i,u i=1}
  let K : Set HalfQuery := (Icc (23/50) (1/2) ×ˢ us) ×ˢ halfNormalized
  let G : Set HalfQuery := interior {p | halfShellGood p}
  let bad := K ∩ Gᶜ
  let depth (p : HalfQuery) := (1:ℝ)/2-p.1.1
  have huClosed : IsClosed {u : Fin 3 → ℝ | ∑ i,u i=1} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hUs : IsCompact us := isCompact_Icc.inter_right huClosed
  have hK : IsCompact K := (isCompact_Icc.prod hUs).prod halfNormalized_compact
  have hC : IsCompact bad := hK.inter_right isOpen_interior.isClosed_compl
  have hDepth : Continuous depth := by dsimp [depth]; fun_prop
  have hPos (p : HalfQuery) (hp : p∈bad) : 0<depth p := by
    have hr : p.1.1≤1/2 := hp.1.1.1.2
    have hne : p.1.1≠1/2 := by
      intro he
      have hPoint := halfShell_point hp.1.1.2.2 (fun i => hθ.trans_le (hp.1.1.2.1.1 i)) hp.1.2
      have he' : p=(((1/2,p.1.2),p.2) : HalfQuery) := by
        rcases p with ⟨⟨r,u⟩,x⟩
        change r=1/2 at he
        subst r
        rfl
      exact hp.2 (he'.symm ▸ hPoint)
    exact sub_pos.mpr (lt_of_le_of_ne hr hne)
  obtain ⟨d,hd,hMin⟩ := hC.exists_forall_le' hDepth.continuousOn hPos
  let δ : ℝ := min (1/25) (d/2)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ≤1/25 := min_le_left _ _
  have hδ₂ : δ≤d/2 := min_le_right _ _
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro r u hr hr' hsum hu
  have hNonneg (i : Fin 3) : 0≤u i := hθ.le.trans (hu i)
  have hU1 (i : Fin 3) : u i≤1 :=
    (Finset.single_le_sum (s:=Finset.univ) (fun j _ => hNonneg j) (Finset.mem_univ i)).trans_eq hsum
  have hUS : u∈us := ⟨⟨hu,hU1⟩,hsum⟩
  have hR : r∈Icc (23/50:ℝ) (1/2) := ⟨by linarith only [hr,hδ₁],hr'⟩
  have hGood (x : Fin 3 → ℝ) (hx : x∈halfNormalized) :
      ∃ h, RayBudget qC (halfRayWeights r u) (shellCoefficients (r,u)) x h := by
    let p : HalfQuery := ((r,u),x)
    have hIn : p∈K := ⟨⟨hR,hUS⟩,hx⟩
    have hG : p∈G := by
      by_contra hn
      have h := hMin p ⟨hIn,hn⟩
      change d≤1/2-r at h
      linarith only [h,hr,hδ₂,hd]
    exact (interior_subset hG) hr' hsum hNonneg hx.1.2
  refine ⟨shellCoefficients (r,u),?_,(halfRayCoefficients_sum hsum _ _).le,?_⟩
  · apply halfRayCoefficients_nonneg _ _ hU1
    · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr')) (sub_nonneg.mpr hr')
    · have h0 : 0≤1/2-r := sub_nonneg.mpr hr'
      have h1 : 1/2-r≤1/25 := by linarith only [hr,hδ₁]
      nlinarith only [mul_le_mul h1 h1 h0 (by norm_num : (0:ℝ)≤1/25)]
  · intro x
    by_cases hx : x=0
    · subst x
      refine ⟨0,?_⟩
      have hZero (i : Fin 4) : signCenters (0:ℝ) 0 0 i=0 := by
        fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
      simp [moment,hZero,Real.zero_rpow (zero_lt_one.trans criticalQ_between_one_two.1).ne']
    obtain ⟨s,main,a,b,ha,hb,hx⟩ := ray_normalize x hx
    have hBound := rayPoint_mem_same_interval (main:=main) (by norm_num : (-1:ℝ)≤1) le_rfl
      (abs_le.mp ha) (abs_le.mp hb)
    have hOne : rayPoint main a b main=1 := by fin_cases main <;> rfl
    have hNorm : rayPoint main a b∈halfNormalized :=
      ⟨⟨fun i => (hBound i).1,fun i => (hBound i).2⟩,mem_iUnion.mpr ⟨main,hOne⟩⟩
    obtain ⟨h,H⟩ := hGood _ hNorm
    exact ⟨s*h,hx.symm ▸ H.scale s⟩


end HlawkaSchatten.Threshold
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ θ : ℝ, 0<θ → ∃ δ : ℝ, 0<δ ∧ δ≤1/25 ∧
      ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 1/2-δ≤w 0 → w 0≤1/2 →
        (∀ i : Fin 3, θ*(1-w 0)≤w i.succ) →
        ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            (∑ i,w i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
              (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2) := by
  intro θ hθ
  obtain ⟨δ,hδ,hδ₁,H⟩ := half_scalar_shell hθ
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro w hsum hlo hhi hsmall
  let r := w 0
  let u : Fin 3 → ℝ := fun i => w i.succ / (1-r)
  have hm : 0<1-r := by dsimp [r]; linarith only [hhi]
  have he : ∑ i : Fin 3,w i.succ = 1-r := by
    rw [Fin.sum_univ_succ] at hsum
    dsimp [r]
    linarith only [hsum]
  have hu : ∑ i,u i=1 := by
    simp only [u,←Finset.sum_div,he,div_self hm.ne']
  have hθu (i : Fin 3) : θ≤u i := (le_div_iff₀ hm).mpr (hsmall i)
  have hW : halfRayWeights r u=w := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change (1-r)*(w j.succ/(1-r))=w j.succ
    rw [mul_comm,div_mul_cancel₀ _ hm.ne']
  have HB := H r u hlo hhi hu hθu
  rw [hW] at HB
  exact HB

#print axioms solution
