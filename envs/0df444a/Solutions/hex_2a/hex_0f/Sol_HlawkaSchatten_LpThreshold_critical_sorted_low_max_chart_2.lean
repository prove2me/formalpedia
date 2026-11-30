-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_low_max_chart_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:38:46.596736+00:00
-- url     : https://prove2.me/submissions/10dd95fd-b91f-42b5-8199-8d85cf807d83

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

namespace HlawkaSeamLowBoxChart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-828527/2097152:ℚ), (-296131/524288:ℚ), (80011/2097152:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)] ![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)],
  cornerProfileOf 2 ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)] ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)],
  cornerProfileOf 2 ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)] ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)],
  cornerProfileOf 2 ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)] ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)],
  cornerProfileOf 2 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)],
  cornerProfileOf 2 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]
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

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half true false

private def box_0000000 : RayRectangle := box_000000.half false false

private def box_00000000 : RayRectangle := box_0000000.half true false

private def box_000000000 : RayRectangle := box_00000000.half false false

private def box_0000000000 : RayRectangle := box_000000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (2095107/2097152:ℚ) (9984548932265,9984548932269) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2099197/2097152:ℚ) (10015459883777,10015459883780) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (15940437/16777216:ℚ) (9221098303938,9221098303946) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16989013/16777216:ℚ) (10200824510864,10200824510868) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16565419/16777216:ℚ) (9800653066471,9800653066475) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (64117745/67108864:ℚ) (9302831003292,9302831003300) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (68312049/67108864:ℚ) (10285652056845,10285652056850) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (65905679/67108864:ℚ) (9717328235679,9717328235684) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (60836069/67108864:ℚ) (8559549144669,8559549144681) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (65030373/67108864:ℚ) (9513572659687,9513572659693) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (64993051/67108864:ℚ) (9504920223958,9504920223965) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-15/16:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000000000 : CornerCheck form profiles criticalQ box_0000000000 :=
  cornerCheck_leaf box_0000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0000000001 : RayRectangle := box_000000000.half true true

private def pw15 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (7560009/8388608:ℚ) (8480297090265,8480297090277) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (8608585/8388608:ℚ) (10418805847498,10418805847503) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (8168631/8388608:ℚ) (9587569977461,9587569977467) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (57554393/67108864:ℚ) (7839362868285,7839362868301) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (65943001/67108864:ℚ) (9726051516526,9726051516531) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (61748697/67108864:ℚ) (8763958123283,8763958123294) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (64080423/67108864:ℚ) (9294249826665,9294249826672) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw19,pw20,pw21,pw22]⟩

private def pw23 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-15/16:ℚ) (-7/8:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000000001 : CornerCheck form profiles criticalQ box_0000000001 :=
  cornerCheck_leaf box_0000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_000000000 : CornerCheck form profiles criticalQ box_000000000 :=
  cornerCheck_split box_000000000 true check_0000000000 check_0000000001

private def box_000000001 : RayRectangle := box_00000000.half false true

private def pw24 := cornerPower qLo qHi (30596033/33554432:ℚ) (8639072948743,8639072948754) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (34790337/33554432:ℚ) (10590044137585,10590044137592) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (32318527/33554432:ℚ) (9422534866503,9422534866510) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (27314357/33554432:ℚ) (7217212259525,7217212259544) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (31508661/33554432:ℚ) (9051048943853,9051048943862) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31405899/33554432:ℚ) (9004307099070,9004307099079) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw27,pw28,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-7/8:ℚ) pw23.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000000001 : CornerCheck form profiles criticalQ box_000000001 :=
  cornerCheck_leaf box_000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00000000 : CornerCheck form profiles criticalQ box_00000000 :=
  cornerCheck_split box_00000000 false check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half true true

private def pw31 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (3369795/4194304:ℚ) (7068693224055,7068693224074) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (4418371/4194304:ℚ) (10859848295421,10859848295430) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3970237/4194304:ℚ) (9166614986883,9166614986891) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw32,pw34]⟩

private def pw35 := cornerPower qLo qHi (24032681/33554432:ℚ) (5892008692331,5892008692355) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (32421289/33554432:ℚ) (9470065243560,9470065243566) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (28226985/33554432:ℚ) (7603130731911,7603130731928) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (30493271/33554432:ℚ) (8593129189927,8593129189938) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-7/8:ℚ) (-3/4:ℚ) pw39.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00000001 : CornerCheck form profiles criticalQ box_00000001 :=
  cornerCheck_leaf box_00000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0000000 : CornerCheck form profiles criticalQ box_0000000 :=
  cornerCheck_split box_0000000 true check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half false true

private def pw40 := cornerPower qLo qHi (13835177/16777216:ℚ) (7366867955633,7366867955651) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (18029481/16777216:ℚ) (11208595709016,11208595709028) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (15524951/16777216:ℚ) (8843071891458,8843071891468) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw31,pw0,![pw40,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (10553501/16777216:ℚ) (4796341033457,4796341033484) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (14747805/16777216:ℚ) (8151808567261,8151808567275) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (14612323/16777216:ℚ) (8033434326586,8033434326601) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw43,pw44,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw39.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000001 : CornerCheck form profiles criticalQ box_0000001 :=
  cornerCheck_leaf box_0000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_000000 : CornerCheck form profiles criticalQ box_000000 :=
  cornerCheck_split box_000000 false check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half true true

private def pw47 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (19917/32768:ℚ) (4542447116736,4542447116764) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (36301/32768:ℚ) (11761999293049,11761999293065) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (29235/32768:ℚ) (8345841290749,8345841290763) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw48,pw49,pw48,pw50]⟩

private def pw51 := cornerPower qLo qHi (7271825/16777216:ℚ) (2657892421825,2657892421851) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (15660433/16777216:ℚ) (8965696959140,8965696959150) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (11466129/16777216:ℚ) (5470170069976,5470170070001) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (13699695/16777216:ℚ) (7252855737814,7252855737833) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw31,pw47,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000001 : CornerCheck form profiles criticalQ box_000001 :=
  cornerCheck_leaf box_000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_00000 : CornerCheck form profiles criticalQ box_00000 :=
  cornerCheck_split box_00000 true check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def box_000010 : RayRectangle := box_00001.half true false

private def pw56 := cornerPower qLo qHi (5454749/8388608:ℚ) (5055295303379,5055295303405) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (9649053/8388608:ℚ) (12484106501164,12484106501186) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (7128163/8388608:ℚ) (7725448306612,7725448306628) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw56,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (3813911/8388608:ℚ) (2867059284882,2867059284909) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (5911063/8388608:ℚ) (5741788167447,5741788167471) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (8008215/8388608:ℚ) (9290870075129,9290870075137) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (6671849/8388608:ℚ) (6956414918377,6956414918397) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw47,pw31,![pw59,pw60,pw61,pw62]⟩

private theorem check_000010 : CornerCheck form profiles criticalQ box_000010 :=
  cornerCheck_leaf box_000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_000011 : RayRectangle := box_00001.half true true

private def pw63 := cornerPower qLo qHi (2173073/8388608:ℚ) (1175536981613,1175536981633) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (6367377/8388608:ℚ) (6460014493070,6460014493091) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (6215535/8388608:ℚ) (6217557914761,6217557914784) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw63,pw64,pw64,pw65]⟩

private theorem check_000011 : CornerCheck form profiles criticalQ box_000011 :=
  cornerCheck_leaf box_000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt13 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_00001 : CornerCheck form profiles criticalQ box_00001 :=
  cornerCheck_split box_00001 true check_000010 check_000011

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw66 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1728957/4194304:ℚ) (2454632208621,2454632208647) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (4874685/4194304:ℚ) (12690446304733,12690446304756) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3513923/4194304:ℚ) (7553837450492,7553837450509) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw67,pw68,pw67,pw69]⟩

private def pw70 := cornerPower qLo qHi (532235/8388608:ℚ) (126435885383,126435885390) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6823691/8388608:ℚ) (7209008606327,7209008606346) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4726539/8388608:ℚ) (4028208071792,4028208071819) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (5759221/8388608:ℚ) (5509778844082,5509778844107) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw47,pw66,![pw70,pw71,pw72,pw73]⟩

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw74.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_leaf box_00010 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw75 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (454269/2097152:ℚ) (885284317019,885284317036) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (2551421/2097152:ℚ) (13644671064956,13644671064988) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1642883/2097152:ℚ) (6791365243654,6791365243675) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw75,![pw76,pw77,pw76,pw78]⟩

private def pw79 := cornerPower qLo qHi (1108603/8388608:ℚ) (404533512280,404533512291) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7280005/8388608:ℚ) (7987898273164,7987898273179) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (3085701/8388608:ℚ) (2049243818615,2049243818640) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (5302907/8388608:ℚ) (4834078337889,4834078337915) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw47,pw75,![pw79,pw80,pw81,pw82]⟩

private def gap8Cap : ℚ := pw46.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_leaf box_00011 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def pw83 := cornerPower qLo qHi (7983819/16777216:ℚ) (3082016721588,3082016721615) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (20566731/16777216:ℚ) (13809647649149,13809647649182) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (12987701/16777216:ℚ) (6664564893885,6664564893907) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw83,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1420467/16777216:ℚ) (199738850299,199738850307) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (9809075/16777216:ℚ) (4271281288231,4271281288258) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (14003379/16777216:ℚ) (7509326101092,7509326101109) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (11162445/16777216:ℚ) (5242327419026,5242327419052) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw66,pw47,![pw86,pw87,pw88,pw89]⟩

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half false true

private def pw90 := cornerPower qLo qHi (1264535/4194304:ℚ) (1495078452153,1495078452175) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5458839/4194304:ℚ) (15183913203828,15183913203874) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (2929769/4194304:ℚ) (5662664102429,5662664102453) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw90,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (376303/4194304:ℚ) (218952819149,218952819158) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1720849/4194304:ℚ) (2436412623105,2436412623132) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3818001/4194304:ℚ) (8615801843592,8615801843604) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2473455/4194304:ℚ) (4329916421100,4329916421127) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw75,pw47,![pw93,pw94,pw95,pw96]⟩

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw97 := cornerPower qLo qHi (1861209/16777216:ℚ) (306535005546,306535005557) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (10721703/16777216:ℚ) (4918065819568,4918065819594) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (10249817/16777216:ℚ) (4579436346639,4579436346667) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw97,pw98,pw98,pw99]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def pw100 := cornerPower qLo qHi (5142885/16777216:ℚ) (1534973987882,1534973987904) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (11634331/16777216:ℚ) (5597899148757,5597899148782) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (7440027/16777216:ℚ) (2755991085945,2755991085972) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (9337189/16777216:ℚ) (3950218385152,3950218385180) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw66,pw75,![pw100,pw101,pw102,pw103]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw104 := cornerPower qLo qHi (598361/2097152:ℚ) (1370010250675,1370010250696) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (974503/2097152:ℚ) (2967907879550,2967907879577) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1498791/2097152:ℚ) (5871805635127,5871805635151) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1122649/2097152:ℚ) (3714184740130,3714184740158) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw75,pw66,![pw104,pw105,pw106,pw107]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw108 := cornerPower qLo qHi (3502047/16777216:ℚ) (834823762465,834823762482) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (11178017/16777216:ℚ) (5253923342159,5253923342184) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9080865/16777216:ℚ) (3779728493475,3779728493503) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (9793503/16777216:ℚ) (4260539124608,4260539124636) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw66,pw46,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (6648097/33554432:ℚ) (768578234597,768578234614) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (18517727/33554432:ℚ) (3897827102380,3897827102408) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (22712031/33554432:ℚ) (5387142874608,5387142874633) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (19231009/33554432:ℚ) (4138460076128,4138460076156) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw46,pw66,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (9929773/33554432:ℚ) (1451627124550,1451627124572) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (19430355/33554432:ℚ) (4206658769067,4206658769094) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (18318381/33554432:ℚ) (3831530727408,3831530727436) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw46,pw46,![pw116,pw117,pw117,pw118]⟩

private def pw119 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw119.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw119 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw120 := cornerPower qLo qHi (13211449/33554432:ℚ) (2282485718709,2282485718735) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (20342983/33554432:ℚ) (4524095563588,4524095563615) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (16148679/33554432:ℚ) (3137584854481,3137584854508) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (17405753/33554432:ℚ) (3533419691945,3533419691973) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw46,pw75,![pw120,pw121,pw122,pw123]⟩

private def gap10Cap : ℚ := pw30.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt26 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw124 := cornerPower qLo qHi (3213863/8388608:ℚ) (2185775218991,2185775219017) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4126169/8388608:ℚ) (3247918156495,3247918156522) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (5174745/8388608:ℚ) (4650218578191,4650218578218) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4262439/8388608:ℚ) (3419564062968,3419564062996) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw75,pw46,![pw124,pw125,pw126,pw127]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt27 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw128 := cornerPower qLo qHi (11570611/33554432:ℚ) (1849794507754,1849794507778) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (19886669/33554432:ℚ) (4364311926259,4364311926287) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (17789517/33554432:ℚ) (3657690418012,3657690418040) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (17862067/33554432:ℚ) (3681361419172,3681361419199) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw46,pw30,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (22785225/67108864:ℚ) (1804895180219,1804895180242) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (35935031/67108864:ℚ) (3715866636118,3715866636146) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (40129335/67108864:ℚ) (4426387840430,4426387840457) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (35368137/67108864:ℚ) (3623386164320,3623386164347) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw30,pw46,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (26066901/67108864:ℚ) (2233937313901,2233937313927) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (36847659/67108864:ℚ) (3866547379975,3866547380003) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (34455509/67108864:ℚ) (3476319843430,3476319843457) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw136,pw137,pw137,pw138]⟩

private def pw139 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap11Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw139.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw139 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw140 := cornerPower qLo qHi (29348577/67108864:ℚ) (2695831977523,2695831977550) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (37760287/67108864:ℚ) (4019427255182,4019427255209) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33565983/67108864:ℚ) (3335152243085,3335152243113) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (33542881/67108864:ℚ) (3331514789816,3331514789843) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw30,pw75,![pw140,pw141,pw142,pw143]⟩

private def gap12Cap : ℚ := pw13.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt31 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw144 := cornerPower qLo qHi (7248145/16777216:ℚ) (2644187371089,2644187371116) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (8480495/16777216:ℚ) (3391389582466,3391389582493) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (9529071/16777216:ℚ) (4079653885486,4079653885513) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (8296721/16777216:ℚ) (3275647898653,3275647898681) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw75,pw30,![pw144,pw145,pw146,pw147]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt32 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def box_001111111100 : RayRectangle := box_00111111110.half true false

private def pw148 := cornerPower qLo qHi (27707739/67108864:ℚ) (2460883246599,2460883246625) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (37303973/67108864:ℚ) (3942713832982,3942713833010) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (35206821/67108864:ℚ) (3597227307457,3597227307485) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (33999195/67108864:ℚ) (3403633097099,3403633097127) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (55059481/134217728:ℚ) (2435873589007,2435873589033) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (70769639/134217728:ℚ) (3626095373066,3626095373093) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (74963943/134217728:ℚ) (3972573212593,3972573212621) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (67642393/134217728:ℚ) (3375433465680,3375433465708) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (58341157/134217728:ℚ) (2669963588652,2669963588679) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (71682267/134217728:ℚ) (3700489234394,3700489234422) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (66729765/134217728:ℚ) (3303537757896,3303537757924) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw156,pw157,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw160.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111100 : CornerCheck form profiles criticalQ box_001111111100 :=
  cornerCheck_leaf box_001111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_001111111101 : RayRectangle := box_00111111110.half true true

private def pw161 := cornerPower qLo qHi (61622833/134217728:ℚ) (2911887181009,2911887181036) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (72594895/134217728:ℚ) (3775439222393,3775439222421) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (68400591/134217728:ℚ) (3435596742745,3435596742772) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (65817137/134217728:ℚ) (3232214949892,3232214949920) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw75,![pw161,pw162,pw163,pw164]⟩

private def gap14Cap : ℚ := pw159.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111101 : CornerCheck form profiles criticalQ box_001111111101 :=
  cornerCheck_leaf box_001111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt36 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_split box_00111111110 true check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw165 := cornerPower qLo qHi (15316709/33554432:ℚ) (2885269930695,2885269930722) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (17189147/33554432:ℚ) (3463980362709,3463980362737) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (18237723/33554432:ℚ) (3804825783730,3804825783758) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16365285/33554432:ℚ) (3204549453601,3204549453629) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw75,pw13,![pw165,pw166,pw167,pw168]⟩

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt37 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def pw169 := cornerPower qLo qHi (119607993/268435456:ℚ) (2776846540078,2776846540105) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (140438855/268435456:ℚ) (3581514235949,3581514235977) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (144633159/268435456:ℚ) (3752523673081,3752523673109) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (132190905/268435456:ℚ) (3253904678580,3253904678607) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw159,pw13,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (126171345/268435456:ℚ) (3022204507732,3022204507760) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (142264111/268435456:ℚ) (3655571386369,3655571386397) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (138069807/268435456:ℚ) (3486230416581,3486230416609) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (130365649/268435456:ℚ) (3182981989099,3182981989126) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw159,pw75,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw178 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap15Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw178.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw178 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def box_00111111111110 : RayRectangle := box_0011111111111.half true false

private def pw179 := cornerPower qLo qHi (122889669/268435456:ℚ) (2898567279659,2898567279686) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (141351483/268435456:ℚ) (3618472886546,3618472886574) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (131278277/268435456:ℚ) (3218371230392,3218371230420) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw179,pw180,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (31453837/67108864:ℚ) (3008700279853,3008700279880) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (34606451/67108864:ℚ) (3500488133037,3500488133065) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (35655027/67108864:ℚ) (3670080566639,3670080566666) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (32502413/67108864:ℚ) (3169216577525,3169216577553) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw75,pw159,![pw182,pw183,pw184,pw185]⟩

private def gap16Cap : ℚ := pw177.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111110 : CornerCheck form profiles criticalQ box_00111111111110 :=
  cornerCheck_leaf box_00111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_00111111111111 : RayRectangle := box_0011111111111.half true true

private def box_001111111111110 : RayRectangle := box_00111111111111.half false false

private def pw186 := cornerPower qLo qHi (248705017/536870912:ℚ) (2953444313005,2953444313033) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (279777287/536870912:ℚ) (3559300078279,3559300078306) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (283971591/536870912:ℚ) (3644243010168,3644243010195) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (261287929/536870912:ℚ) (3193759002185,3193759002212) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw177,pw159,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (255268369/536870912:ℚ) (3077929069803,3077929069831) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (281602543/536870912:ℚ) (3596174233921,3596174233949) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (277408239/536870912:ℚ) (3511649648973,3511649649001) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (259462673/536870912:ℚ) (3158470236440,3158470236467) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw177,pw75,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw195 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw195.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw195 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111110 : CornerCheck form profiles criticalQ box_001111111111110 :=
  cornerCheck_leaf box_001111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt44 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_001111111111111 : RayRectangle := box_00111111111111.half false true

private def pw196 := cornerPower qLo qHi (2017141/4194304:ℚ) (3134028490716,3134028490744) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2177163/4194304:ℚ) (3537136971856,3537136971884) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw196,pw197,pw197,pw196]⟩

private def gap18Cap : ℚ := pw194.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw194 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111111 : CornerCheck form profiles criticalQ box_001111111111111 :=
  cornerCheck_leaf box_001111111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

private def pw198 := cornerPower qLo qHi (396609/8388608:ℚ) (79324231379,79324231385) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (12186303/8388608:ℚ) (18073926103846,18073926103921) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (4590913/8388608:ℚ) (3846549623110,3846549623137) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw198,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (3678285/8388608:ℚ) (2707153337551,2707153337578) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (516019/8388608:ℚ) (120384907578,120384907585) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (8904627/8388608:ℚ) (10992373376172,10992373376182) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw201,pw202,pw203,pw201]⟩

private def gap19Cap : ℚ := pw66.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt24 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw204 := cornerPower qLo qHi (4430891/16777216:ℚ) (1212073590224,1212073590244) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3957717/16777216:ℚ) (1013426822096,1013426822115) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (16540629/16777216:ℚ) (9777417249914,9777417249918) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (8625195/16777216:ℚ) (3483561984323,3483561984351) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw66,pw47,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (7712567/16777216:ℚ) (2917708880365,2917708880392) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (4870345/16777216:ℚ) (1408060366601,1408060366622) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (13258953/16777216:ℚ) (6886521839518,6886521839539) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw208,pw209,pw210,pw208]⟩

private def gap20Cap : ℚ := pw46.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt27 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw211 := cornerPower qLo qHi (12499455/33554432:ℚ) (2090618847301,2090618847326) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (12666369/33554432:ℚ) (2135039543090,2135039543115) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (25249281/33554432:ℚ) (6371706208239,6371706208261) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (16693759/33554432:ℚ) (3307090673714,3307090673742) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw46,pw66,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (15781131/33554432:ℚ) (3025155024644,3025155024671) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (13578997/33554432:ℚ) (2383946182634,2383946182660) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (21967605/33554432:ℚ) (5109976668828,5109976668854) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw46,pw46,![pw215,pw216,pw217,pw215]⟩

private def gap21Cap : ℚ := pw30.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt32 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw218 := cornerPower qLo qHi (28636583/67108864:ℚ) (2592912389707,2592912389733) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (30083673/67108864:ℚ) (2803634253837,2803634253864) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (42666585/67108864:ℚ) (4878098327353,4878098327379) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (32830887/67108864:ℚ) (3220130474673,3220130474701) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw30,pw46,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (31918259/67108864:ℚ) (3079414174406,3079414174434) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (30996301/67108864:ℚ) (2939629533150,2939629533177) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (39384909/67108864:ℚ) (4296950634986,4296950635014) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw222,pw223,pw224,pw222]⟩

private def gap22Cap : ℚ := pw13.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt37 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw225 := cornerPower qLo qHi (60910839/134217728:ℚ) (2858742998723,2858742998750) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (64918281/134217728:ℚ) (3162531628271,3162531628299) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (77501193/134217728:ℚ) (4187782076766,4187782076794) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (65105143/134217728:ℚ) (3176971827219,3176971827246) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (64192515/134217728:ℚ) (3106677039298,3106677039325) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (65830909/134217728:ℚ) (3233286972220,3233286972248) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (74219517/134217728:ℚ) (3910229158939,3910229158967) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw229,pw230,pw231,pw229]⟩

private def gap23Cap : ℚ := pw159.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_leaf box_010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt42 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def box_01010101010100 : RayRectangle := box_0101010101010.half true false

private def pw232 := cornerPower qLo qHi (125459351/268435456:ℚ) (2995218385204,2995218385231) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (134587497/268435456:ℚ) (3347900263092,3347900263120) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (147170409/268435456:ℚ) (3857394597886,3857394597914) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (129653655/268435456:ℚ) (3155473197275,3155473197302) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw159,pw13,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (128741027/268435456:ℚ) (3120341704423,3120341704450) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (135500125/268435456:ℚ) (3383953167067,3383953167095) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (143888733/268435456:ℚ) (3721957480361,3721957480389) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw236,pw237,pw238,pw236]⟩

private def gap24Cap : ℚ := pw177.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010100 : CornerCheck form profiles criticalQ box_01010101010100 :=
  cornerCheck_leaf box_01010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt46 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_01010101010101 : RayRectangle := box_0101010101010.half true true

private def box_010101010101010 : RayRectangle := box_01010101010101.half false false

private def pw239 := cornerPower qLo qHi (254556375/536870912:ℚ) (3064333345309,3064333345336) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (273925929/536870912:ℚ) (3442038628736,3442038628764) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (286508841/536870912:ℚ) (3695985431322,3695985431349) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (258750679/536870912:ℚ) (3144744097562,3144744097590) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw177,pw159,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (261119727/536870912:ℚ) (3190501001607,3190501001634) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (275751185/536870912:ℚ) (3478461163560,3478461163588) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (279945489/536870912:ℚ) (3562692256408,3562692256436) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (256925423/536870912:ℚ) (3109656894488,3109656894515) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw177,pw75,![pw243,pw244,pw245,pw246]⟩

private def gap25Cap : ℚ := pw194.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw194 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010101010 : CornerCheck form profiles criticalQ box_010101010101010 :=
  cornerCheck_leaf box_010101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt49 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_010101010101011 : RayRectangle := box_01010101010101.half false true

private def pw247 := cornerPower qLo qHi (132022703/268435456:ℚ) (3247344861751,3247344861778) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (136412753/268435456:ℚ) (3420148395820,3420148395847) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (140607057/268435456:ℚ) (3588315374635,3588315374663) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (127828399/268435456:ℚ) (3085355591308,3085355591336) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw159,pw75,![pw247,pw248,pw249,pw250]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw195.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw195 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010101011 : CornerCheck form profiles criticalQ box_010101010101011 :=
  cornerCheck_leaf box_010101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt61 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_01010101010101 : CornerCheck form profiles criticalQ box_01010101010101 :=
  cornerCheck_split box_01010101010101 false check_010101010101010 check_010101010101011

private theorem check_0101010101010 : CornerCheck form profiles criticalQ box_0101010101010 :=
  cornerCheck_split box_0101010101010 true check_01010101010100 check_01010101010101

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def box_01010101010110 : RayRectangle := box_0101010101011.half true false

private def pw251 := cornerPower qLo qHi (65833353/134217728:ℚ) (3233477228635,3233477228663) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (66287223/134217728:ℚ) (3268880900989,3268880901016) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (72578679/134217728:ℚ) (3774102639946,3774102639974) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (63736201/134217728:ℚ) (3071747752077,3071747752104) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw13,pw159,![pw251,pw252,pw253,pw254]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw178.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw178 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101010110 : CornerCheck form profiles criticalQ box_01010101010110 :=
  cornerCheck_leaf box_01010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt59 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_01010101010111 : RayRectangle := box_0101010101011.half true true

private def pw255 := cornerPower qLo qHi (67474191/134217728:ℚ) (3362139803084,3362139803111) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (66743537/134217728:ℚ) (3304618449803,3304618449830) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (70937841/134217728:ℚ) (3639764604221,3639764604248) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (63279887/134217728:ℚ) (3036964443356,3036964443383) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw13,pw75,![pw255,pw256,pw257,pw258]⟩

private theorem check_01010101010111 : CornerCheck form profiles criticalQ box_01010101010111 :=
  cornerCheck_leaf box_01010101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_0101010101011 : CornerCheck form profiles criticalQ box_0101010101011 :=
  cornerCheck_split box_0101010101011 true check_01010101010110 check_01010101010111

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw259 := cornerPower qLo qHi (33559097/67108864:ℚ) (3334067876209,3334067876236) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (31452615/67108864:ℚ) (3008515016058,3008515016085) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (37744071/67108864:ℚ) (4016691753050,4016691753077) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (31461945/67108864:ℚ) (3009929616327,3009929616354) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw259,pw260,pw261,pw262]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw160.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010110 : CornerCheck form profiles criticalQ box_010101010110 :=
  cornerCheck_leaf box_010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt57 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def box_0101010101110 : RayRectangle := box_010101010111.half true false

private def pw263 := cornerPower qLo qHi (8594879/16777216:ℚ) (3464175520463,3464175520491) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (7920193/16777216:ℚ) (3043178143272,3043178143300) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (9230913/16777216:ℚ) (3879193806612,3879193806639) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (7808447/16777216:ℚ) (2975407254126,2975407254153) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw30,pw159,![pw263,pw264,pw265,pw266]⟩

private theorem check_0101010101110 : CornerCheck form profiles criticalQ box_0101010101110 :=
  cornerCheck_leaf box_0101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt65 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_0101010101111 : RayRectangle := box_010101010111.half true true

private def pw267 := cornerPower qLo qHi (35199935/67108864:ℚ) (3596112237194,3596112237222) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (31908929/67108864:ℚ) (3077987606622,3077987606649) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (36103233/67108864:ℚ) (3743471525487,3743471525515) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (31005631/67108864:ℚ) (2941032093634,2941032093661) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw30,pw75,![pw267,pw268,pw269,pw270]⟩

private theorem check_0101010101111 : CornerCheck form profiles criticalQ box_0101010101111 :=
  cornerCheck_leaf box_0101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

private def pw271 := cornerPower qLo qHi (17421969/33554432:ℚ) (3538638645658,3538638645686) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (14035311/33554432:ℚ) (2512161469441,2512161469467) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (20326767/33554432:ℚ) (4518381059019,4518381059046) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (15324817/33554432:ℚ) (2887691076534,2887691076562) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw46,pw30,![pw271,pw272,pw273,pw274]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw139.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw139 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt55 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def box_01010101110 : RayRectangle := box_0101010111.half true false

private def pw275 := cornerPower qLo qHi (4560597/8388608:ℚ) (3806368433323,3806368433351) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (3565867/8388608:ℚ) (2577194454225,2577194454251) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (4876587/8388608:ℚ) (4232765071883,4232765071910) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (3774165/8388608:ℚ) (2819847453417,2819847453444) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw46,pw13,![pw275,pw276,pw277,pw278]⟩

private theorem check_01010101110 : CornerCheck form profiles criticalQ box_01010101110 :=
  cornerCheck_leaf box_01010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01010101111 : RayRectangle := box_0101010111.half true true

private def pw279 := cornerPower qLo qHi (19062807/33554432:ℚ) (4081236752726,4081236752753) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (14491625/33554432:ℚ) (2642838827101,2642838827128) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (18685929/33554432:ℚ) (3954091782867,3954091782895) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (14868503/33554432:ℚ) (2752600980159,2752600980186) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw46,pw75,![pw279,pw280,pw281,pw282]⟩

private theorem check_01010101111 : CornerCheck form profiles criticalQ box_01010101111 :=
  cornerCheck_leaf box_01010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt69 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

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

private def pw283 := cornerPower qLo qHi (9353405/16777216:ℚ) (3961097365112,3961097365140) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (5326659/16777216:ℚ) (1622813673694,1622813673717) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (11618115/16777216:ℚ) (5585537703039,5585537703064) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (7256253/16777216:ℚ) (2648877017855,2648877017882) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw66,pw46,![pw283,pw284,pw285,pw286]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw119.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw119 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt53 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def pw287 := cornerPower qLo qHi (79483/131072:ℚ) (4525739999302,4525739999329) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (43397/131072:ℚ) (1734356633525,1734356633548) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (84357/131072:ℚ) (4973429078227,4973429078254) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (54907/131072:ℚ) (2518087783913,2518087783939) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw66,pw30,![pw287,pw288,pw289,pw290]⟩

private theorem check_010101110 : CornerCheck form profiles criticalQ box_010101110 :=
  cornerCheck_leaf box_010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt70 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_010101111 : RayRectangle := box_01010111.half true true

private def pw291 := cornerPower qLo qHi (10994243/16777216:ℚ) (5117677315524,5117677315550) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (5782973/16777216:ℚ) (1848612591750,1848612591774) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (9977277/16777216:ℚ) (4387948239440,4387948239467) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (6799939/16777216:ℚ) (2389759101788,2389759101814) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw66,pw75,![pw291,pw292,pw293,pw294]⟩

private theorem check_010101111 : CornerCheck form profiles criticalQ box_010101111 :=
  cornerCheck_leaf box_010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt72 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_split box_01010111 true check_010101110 check_010101111

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw295 := cornerPower qLo qHi (5319123/8388608:ℚ) (4857528750701,4857528750728) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (972333/8388608:ℚ) (328604433158,328604433168) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (7263789/8388608:ℚ) (7959715712176,7959715712191) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (3221971/8388608:ℚ) (2194521654456,2194521654481) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw47,pw66,![pw295,pw296,pw297,pw298]⟩

private def gap31Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw74.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt51 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw299 := cornerPower qLo qHi (3069771/4194304:ℚ) (6097504241780,6097504241803) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (600245/4194304:ℚ) (458951154327,458951154339) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (3221685/4194304:ℚ) (6582638745307,6582638745328) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1496907/4194304:ℚ) (1953370476211,1953370476235) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw47,pw46,![pw299,pw300,pw301,pw302]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt73 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half true true

private def pw303 := cornerPower qLo qHi (6959961/8388608:ℚ) (7438516594793,7438516594811) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (1428647/8388608:ℚ) (604694969767,604694969782) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (5622951/8388608:ℚ) (5304585288542,5304585288568) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2765657/8388608:ℚ) (1722740690621,1722740690644) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw47,pw75,![pw303,pw304,pw305,pw306]⟩

private theorem check_0101111 : CornerCheck form profiles criticalQ box_0101111 :=
  cornerCheck_leaf box_0101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt75 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw307 := cornerPower qLo qHi (207643/524288:ℚ) (2303799486572,2303799486598) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (840933/524288:ℚ) (21145638231388,21145638231498) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw307,pw307,pw308,pw307]⟩

private def pw309 := cornerPower qLo qHi (1650991/2097152:ℚ) (6844564944743,6844564944764) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (602415/2097152:ℚ) (1384751090305,1384751090326) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (2543313/2097152:ℚ) (13576010139570,13576010139601) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw309,pw310,pw311,pw310]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw55.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw312 := cornerPower qLo qHi (4122401/4194304:ℚ) (9729655311455,9729655311460) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (976673/4194304:ℚ) (992796501648,992796501667) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (4266207/4194304:ℚ) (10273069443659,10273069443664) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw312,pw313,pw314,pw313]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt76 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw315 := cornerPower qLo qHi (1235705/1048576:ℚ) (12972731439835,12972731439860) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (187129/1048576:ℚ) (651209672400,651209672415) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (861447/1048576:ℚ) (7323009727275,7323009727293) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw75,![pw315,pw316,pw317,pw316]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt78 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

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

private def pw318 := cornerPower qLo qHi (183075/1048576:ℚ) (628991235108,628991235123) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (1389789/1048576:ℚ) (15628543588874,15628543588924) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (707363/1048576:ℚ) (5358443505505,5358443505531) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw318,pw319,pw318,pw320]⟩

private def pw321 := cornerPower qLo qHi (4390279/8388608:ℚ) (3583538407376,3583538407404) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8192633/8388608:ℚ) (9632258769250,9632258769256) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (195975/8388608:ℚ) (25950800237,25950800242) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw321,pw322,pw323,pw321]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt83 pt20 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def pw324 := cornerPower qLo qHi (1186569/2097152:ℚ) (4054901144748,4054901144776) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (3007735/2097152:ℚ) (17710076589769,17710076589840) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw324,pw325,pw324,pw324]⟩

private def pw326 := cornerPower qLo qHi (7671955/8388608:ℚ) (8680186304573,8680186304584) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (9105261/8388608:ℚ) (11387506183689,11387506183702) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (3477651/8388608:ℚ) (2476875354860,2476875354887) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw326,pw327,pw328,pw328]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw329 := cornerPower qLo qHi (2749441/8388608:ℚ) (1706758426769,1706758426792) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (7736319/8388608:ℚ) (8795890243409,8795890243419) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1444863/8388608:ℚ) (615609657148,615609657163) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (4846593/8388608:ℚ) (4191576292062,4191576292089) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw47,pw66,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (8424561/16777216:ℚ) (3356005170840,3356005170867) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (12546959/16777216:ℚ) (6309677840672,6309677840695) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (4158351/16777216:ℚ) (1096053356236,1096053356256) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw333,pw334,pw335,pw333]⟩

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_leaf box_101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt87 pt26 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_101001 : RayRectangle := box_10100.half true true

private def pw336 := cornerPower qLo qHi (11706237/16777216:ℚ) (5652834444259,5652834444284) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (13459587/16777216:ℚ) (7052414855491,7052414855511) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (876675/16777216:ℚ) (92953607757,92953607763) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (7511933/16777216:ℚ) (2798327269084,2798327269111) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw66,pw47,![pw336,pw337,pw338,pw339]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt84 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw340 := cornerPower qLo qHi (6783723/16777216:ℚ) (2380732823609,2380732823635) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (12090645/16777216:ℚ) (5949859488959,5949859488983) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (5799189/16777216:ℚ) (1856835271384,1856835271408) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (8880875/16777216:ℚ) (3648645755093,3648645755121) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw66,pw46,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (16493125/33554432:ℚ) (3244316123116,3244316123144) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (21255611/33554432:ℚ) (4849975029638,4849975029665) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (12867003/33554432:ℚ) (2188888876406,2188888876431) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw46,pw46,![pw344,pw345,pw346,pw344]⟩

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_leaf box_10101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt90 pt31 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def pw347 := cornerPower qLo qHi (19774801/33554432:ℚ) (4325464440425,4325464440453) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (22168239/33554432:ℚ) (5184144716781,5184144716807) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (9585327/33554432:ℚ) (1372631041344,1372631041365) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (15580497/33554432:ℚ) (2964423770760,2964423770787) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw46,pw66,![pw347,pw348,pw349,pw350]⟩

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_leaf box_10101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt88 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def box_1010101000 : RayRectangle := box_101010100.half true false

private def pw351 := cornerPower qLo qHi (14852287/33554432:ℚ) (2747844341461,2747844341488) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (20799297/33554432:ℚ) (4685989712782,4685989712809) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (14507841/33554432:ℚ) (2647527591501,2647527591528) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (16949439/33554432:ℚ) (3387729603955,3387729603983) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw46,pw30,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (32630253/67108864:ℚ) (3188996342292,3188996342319) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (38672915/67108864:ℚ) (4174484041087,4174484041114) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (30284307/67108864:ℚ) (2833327628588,2833327628615) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw355,pw356,pw357,pw355]⟩

private theorem check_1010101000 : CornerCheck form profiles criticalQ box_1010101000 :=
  cornerCheck_leaf box_1010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt93 pt36 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def pw358 := cornerPower qLo qHi (35911929/67108864:ℚ) (3712081086090,3712081086117) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (39585543/67108864:ℚ) (4331696264432,4331696264459) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (27002631/67108864:ℚ) (2362366875232,2362366875258) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (31717625/67108864:ℚ) (3048790834756,3048790834784) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw30,pw46,![pw358,pw359,pw360,pw361]⟩

private theorem check_1010101001 : CornerCheck form profiles criticalQ box_1010101001 :=
  cornerCheck_leaf box_1010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def box_101010101000 : RayRectangle := box_10101010100.half true false

private def pw362 := cornerPower qLo qHi (30989415/67108864:ℚ) (2938594532741,2938594532768) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (38216601/67108864:ℚ) (4096684893385,4096684893412) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (31925145/67108864:ℚ) (3080467208232,3080467208259) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (33086567/67108864:ℚ) (3259968118518,3259968118546) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (64904509/134217728:ℚ) (3161468325556,3161468325584) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (73507523/134217728:ℚ) (3850942424536,3850942424564) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (65118915/134217728:ℚ) (3178037051213,3178037051240) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw366,pw367,pw368,pw366]⟩

private theorem check_101010101000 : CornerCheck form profiles criticalQ box_101010101000 :=
  cornerCheck_leaf box_101010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt96 pt41 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_101010101001 : RayRectangle := box_10101010100.half true true

private def pw369 := cornerPower qLo qHi (68186185/134217728:ℚ) (3418543784172,3418543784200) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (74420151/134217728:ℚ) (3926995979658,3926995979686) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (61837239/134217728:ℚ) (2927961416550,2927961416577) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (63991881/134217728:ℚ) (3091301233853,3091301233881) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw369,pw370,pw371,pw372]⟩

private theorem check_101010101001 : CornerCheck form profiles criticalQ box_101010101001 :=
  cornerCheck_leaf box_101010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt94 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_10101010100 : CornerCheck form profiles criticalQ box_10101010100 :=
  cornerCheck_split box_10101010100 true check_101010101000 check_101010101001

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def box_1010101010100 : RayRectangle := box_101010101010.half false false

private def pw373 := cornerPower qLo qHi (132734697/268435456:ℚ) (3275145777348,3275145777376) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (144089367/268435456:ℚ) (3730186444863,3730186444891) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (131506455/268435456:ℚ) (3227241906099,3227241906126) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (128540393/268435456:ℚ) (3112637803920,3112637803948) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw159,pw13,![pw373,pw374,pw375,pw376]⟩

private theorem check_1010101010100 : CornerCheck form profiles criticalQ box_1010101010100 :=
  cornerCheck_leaf box_1010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt97 pt44 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1010101010101 : RayRectangle := box_101010101010.half false true

private def box_10101010101010 : RayRectangle := box_1010101010101.half true false

private def box_101010101010100 : RayRectangle := box_10101010101010.half true false

private def pw377 := cornerPower qLo qHi (127812183/268435456:ℚ) (3084735258876,3084735258904) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (142720425/268435456:ℚ) (3674172963030,3674172963057) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (136428969/268435456:ℚ) (3420792814027,3420792814055) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (129909335/268435456:ℚ) (3165341576545,3165341576572) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw159,pw177,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (65368931/134217728:ℚ) (3197397960560,3197397960588) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (69897373/134217728:ℚ) (3555514171742,3555514171770) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (68848797/134217728:ℚ) (3471346226654,3471346226682) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (64320355/134217728:ℚ) (3116488875605,3116488875632) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw75,pw177,![pw381,pw382,pw383,pw384]⟩

private theorem check_101010101010100 : CornerCheck form profiles criticalQ box_101010101010100 :=
  cornerCheck_leaf box_101010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt100 pt49 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_101010101010101 : RayRectangle := box_10101010101010.half true true

private def pw385 := cornerPower qLo qHi (129453021/268435456:ℚ) (3147737372841,3147737372868) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (143176739/268435456:ℚ) (3692809362368,3692809362395) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (134788131/268435456:ℚ) (3355813981547,3355813981575) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw385,pw386,pw387,pw385]⟩

private def pw388 := cornerPower qLo qHi (33094675/67108864:ℚ) (3261234386139,3261234386167) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (35062765/67108864:ℚ) (3573926494947,3573926494975) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (34014189/67108864:ℚ) (3406012492475,3406012492502) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (32046099/67108864:ℚ) (3098985617121,3098985617148) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw75,pw159,![pw388,pw389,pw390,pw391]⟩

private theorem check_101010101010101 : CornerCheck form profiles criticalQ box_101010101010101 :=
  cornerCheck_leaf box_101010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt102 pt101 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_10101010101010 : CornerCheck form profiles criticalQ box_10101010101010 :=
  cornerCheck_split box_10101010101010 true check_101010101010100 check_101010101010101

private def box_10101010101011 : RayRectangle := box_1010101010101.half true true

private def pw392 := cornerPower qLo qHi (16957547/33554432:ℚ) (3390298502173,3390298502201) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (17645461/33554432:ℚ) (3610856321635,3610856321663) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (16596885/33554432:ℚ) (3276725214629,3276725214657) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (15908971/33554432:ℚ) (3064088384948,3064088384975) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw75,pw13,![pw392,pw393,pw394,pw395]⟩

private theorem check_10101010101011 : CornerCheck form profiles criticalQ box_10101010101011 :=
  cornerCheck_leaf box_10101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt99 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1010101010101 : CornerCheck form profiles criticalQ box_1010101010101 :=
  cornerCheck_split box_1010101010101 true check_10101010101010 check_10101010101011

private theorem check_101010101010 : CornerCheck form profiles criticalQ box_101010101010 :=
  cornerCheck_split box_101010101010 false check_1010101010100 check_1010101010101

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw396 := cornerPower qLo qHi (139298049/268435456:ℚ) (3535512314757,3535512314785) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (145914623/268435456:ℚ) (3805356467177,3805356467205) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (124943103/268435456:ℚ) (2975707384948,2975707384975) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (126715137/268435456:ℚ) (3042875518550,3042875518578) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw159,pw30,![pw396,pw397,pw398,pw399]⟩

private theorem check_1010101010110 : CornerCheck form profiles criticalQ box_1010101010110 :=
  cornerCheck_leaf box_1010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt98 pt99 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private def box_10101010101110 : RayRectangle := box_1010101010111.half true false

private def pw400 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (136016373/268435456:ℚ) (3404410332086,3404410332113) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (145001995/268435456:ℚ) (3767702267496,3767702267524) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (128224779/268435456:ℚ) (3100533157477,3100533157505) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (127627765/268435456:ℚ) (3077683708875,3077683708903) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw159,pw400,![pw401,pw402,pw403,pw404]⟩

private def pw405 := cornerPower qLo qHi (34735513/67108864:ℚ) (3521202046085,3521202046113) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (35519079/67108864:ℚ) (3647926074737,3647926074764) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (32373351/67108864:ℚ) (3149293852654,3149293852681) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (31589785/67108864:ℚ) (3029337226742,3029337226769) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw75,pw400,![pw405,pw406,pw407,pw408]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (3/64:ℚ) pw160.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101010101110 : CornerCheck form profiles criticalQ box_10101010101110 :=
  cornerCheck_leaf box_10101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt106 pt104 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_10101010101111 : RayRectangle := box_1010101010111.half true true

private def pw409 := cornerPower qLo qHi (8888983/16777216:ℚ) (3653926857787,3653926857815) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (8936809/16777216:ℚ) (3685135380500,3685135380528) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (7888233/16777216:ℚ) (3023737787266,3023737787293) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (7840407/16777216:ℚ) (2994732579458,2994732579485) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw75,pw30,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap34Cap : ℚ := cornerSeparatedError qHi (3/64:ℚ) (1/16:ℚ) pw413.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw413 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101010101111 : CornerCheck form profiles criticalQ box_10101010101111 :=
  cornerCheck_leaf box_10101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt105 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1010101010111 : CornerCheck form profiles criticalQ box_1010101010111 :=
  cornerCheck_split box_1010101010111 true check_10101010101110 check_10101010101111

private theorem check_101010101011 : CornerCheck form profiles criticalQ box_101010101011 :=
  cornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : CornerCheck form profiles criticalQ box_10101010101 :=
  cornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw414 := cornerPower qLo qHi (74749537/134217728:ℚ) (3954579871331,3954579871359) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (76245407/134217728:ℚ) (4080742951867,4080742951895) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (55273887/134217728:ℚ) (2450924841791,2450924841818) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (62166625/134217728:ℚ) (2952719383105,2952719383133) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw13,pw46,![pw414,pw415,pw416,pw417]⟩

private theorem check_10101010110 : CornerCheck form profiles criticalQ box_10101010110 :=
  cornerCheck_leaf box_10101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt98 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half true false

private def box_1010101011100 : RayRectangle := box_101010101110.half false false

private def pw418 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (71467861/134217728:ℚ) (3682961609022,3682961609050) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (75332779/134217728:ℚ) (4003597076424,4003597076451) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (58555563/134217728:ℚ) (2685532295967,2685532295994) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (63079253/134217728:ℚ) (3021717091060,3021717091087) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw13,pw418,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (145861401/268435456:ℚ) (3803156782780,3803156782808) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (147739879/268435456:ℚ) (3881078561368,3881078561396) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (118379751/268435456:ℚ) (2731787036997,2731787037024) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (124889881/268435456:ℚ) (2973698597422,2973698597449) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw159,pw418,![pw423,pw424,pw425,pw426]⟩

private def gap35Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw139.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw139 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101011100 : CornerCheck form profiles criticalQ box_1010101011100 :=
  cornerCheck_leaf box_1010101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt110 pt105 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1010101011101 : RayRectangle := box_101010101110.half false true

private def box_10101010111010 : RayRectangle := box_1010101011101.half false false

private def pw427 := cornerPower qLo qHi (281521777/536870912:ℚ) (3594539619656,3594539619684) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (288903567/536870912:ℚ) (3745067880210,3745067880238) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (251154831/536870912:ℚ) (2999687106649,2999687106676) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (252161649/536870912:ℚ) (3018768628410,3018768628437) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw177,pw30,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (294648481/536870912:ℚ) (3863787095435,3863787095463) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (292554079/536870912:ℚ) (3820347748466,3820347748494) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (238028127/536870912:ℚ) (2755023566744,2755023566771) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (248511137/536870912:ℚ) (2949795957090,2949795957117) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw177,pw418,![pw431,pw432,pw433,pw434]⟩

private theorem check_10101010111010 : CornerCheck form profiles criticalQ box_10101010111010 :=
  cornerCheck_leaf box_10101010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_10101010111011 : RayRectangle := box_1010101011101.half false true

private def pw435 := cornerPower qLo qHi (18598385/33554432:ℚ) (3924770597145,3924770597173) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (18101775/33554432:ℚ) (3759971171873,3759971171901) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (14956047/33554432:ℚ) (2778332654091,2778332654118) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (15452657/33554432:ℚ) (2925964588007,2925964588034) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw75,pw418,![pw435,pw436,pw437,pw438]⟩

private theorem check_10101010111011 : CornerCheck form profiles criticalQ box_10101010111011 :=
  cornerCheck_leaf box_10101010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt113 pt108 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1010101011101 : CornerCheck form profiles criticalQ box_1010101011101 :=
  cornerCheck_split box_1010101011101 false check_10101010111010 check_10101010111011

private theorem check_101010101110 : CornerCheck form profiles criticalQ box_101010101110 :=
  cornerCheck_split box_101010101110 false check_1010101011100 check_1010101011101

private def box_101010101111 : RayRectangle := box_10101010111.half true true

private def pw439 := cornerPower qLo qHi (4854701/8388608:ℚ) (4202695809885,4202695809913) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (4582483/8388608:ℚ) (3835360772464,3835360772491) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (3533907/8388608:ℚ) (2540679865068,2540679865095) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (3806125/8388608:ℚ) (2857787997458,2857787997486) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw75,pw46,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap36Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw443.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw443 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101010101111 : CornerCheck form profiles criticalQ box_101010101111 :=
  cornerCheck_leaf box_101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt109 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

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

private def pw444 := cornerPower qLo qHi (42475281/67108864:ℚ) (4843477658956,4843477658983) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (41410799/67108864:ℚ) (4652504619151,4652504619178) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (20439279/67108864:ℚ) (1519361689620,1519361689643) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (29892369/67108864:ℚ) (2775429369221,2775429369248) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw30,pw66,![pw444,pw445,pw446,pw447]⟩

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_leaf box_101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt92 pt95 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_101010111 : RayRectangle := box_10101011.half false true

private def box_1010101110 : RayRectangle := box_101010111.half true false

private def box_10101011100 : RayRectangle := box_1010101110.half false false

private def pw448 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (39193605/67108864:ℚ) (4263917049258,4263917049285) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (40498171/67108864:ℚ) (4491043157440,4491043157467) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (23720955/67108864:ℚ) (1923779550895,1923779550919) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (30804997/67108864:ℚ) (2910925664804,2910925664831) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw30,pw448,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (81312889/134217728:ℚ) (4518893778995,4518893779023) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (78070663/134217728:ℚ) (4236658220408,4236658220436) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (48710535/134217728:ℚ) (2005950158885,2005950158909) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (60341369/134217728:ℚ) (2816497578577,2816497578604) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw13,pw448,![pw453,pw454,pw455,pw456]⟩

private def gap37Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw119.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw119 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101011100 : CornerCheck form profiles criticalQ box_10101011100 :=
  cornerCheck_leaf box_10101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt117 pt109 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_10101011101 : RayRectangle := box_1010101110.half false true

private def pw457 := cornerPower qLo qHi (10529821/16777216:ℚ) (4779294778021,4779294778047) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (9393123/16777216:ℚ) (3987789965009,3987789965037) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (6247395/16777216:ℚ) (2089382310598,2089382310623) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (7384093/16777216:ℚ) (2723223748001,2723223748027) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw75,pw448,![pw457,pw458,pw459,pw460]⟩

private theorem check_10101011101 : CornerCheck form profiles criticalQ box_10101011101 :=
  cornerCheck_leaf box_10101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1010101110 : CornerCheck form profiles criticalQ box_1010101110 :=
  cornerCheck_split box_1010101110 false check_10101011100 check_10101011101

private def box_1010101111 : RayRectangle := box_101010111.half true true

private def pw461 := cornerPower qLo qHi (354695/524288:ℚ) (5382801007913,5382801007938) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (300665/524288:ℚ) (4142400578169,4142400578197) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (169593/524288:ℚ) (1671520159169,1671520159193) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (223623/524288:ℚ) (2591070091706,2591070091733) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw75,pw66,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw465.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw465 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101111 : CornerCheck form profiles criticalQ box_1010101111 :=
  cornerCheck_leaf box_1010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt116 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_split box_101010111 true check_1010101110 check_1010101111

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def pw466 := cornerPower qLo qHi (26338153/33554432:ℚ) (6812681592049,6812681592070) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (23993495/33554432:ℚ) (5876789070138,5876789070162) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (3021975/33554432:ℚ) (220285874876,220285874885) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (13755241/33554432:ℚ) (2433173331380,2433173331406) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw46,pw47,![pw466,pw467,pw468,pw469]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt89 pt92 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half true false

private def pw470 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (23056477/33554432:ℚ) (5517207981118,5517207981143) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (23080867/33554432:ℚ) (5526461172154,5526461172179) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (6303651/33554432:ℚ) (706426897242,706426897258) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (14667869/33554432:ℚ) (2693963015886,2693963015913) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw46,pw470,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (6495539/8388608:ℚ) (6667311665792,6667311665813) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (5038797/8388608:ℚ) (4458080286106,4458080286133) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (1893069/8388608:ℚ) (944679662067,944679662085) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (3349811/8388608:ℚ) (2334122474421,2334122474447) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw75,pw470,![pw475,pw476,pw477,pw478]⟩

private def gap39Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw74.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw74 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101110 : CornerCheck form profiles criticalQ box_10101110 :=
  cornerCheck_leaf box_10101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt122 pt120 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_10101111 : RayRectangle := box_1010111.half true true

private def pw479 := cornerPower qLo qHi (3657979/4194304:ℚ) (8050513709230,8050513709245) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (2633477/4194304:ℚ) (4782235241266,4782235241293) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (536325/4194304:ℚ) (383937906444,383937906455) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (1560827/4194304:ℚ) (2087216305552,2087216305577) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw75,pw47,![pw479,pw480,pw481,pw482]⟩

private def pw483 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap40Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw483.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw483 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101111 : CornerCheck form profiles criticalQ box_10101111 :=
  cornerCheck_leaf box_10101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt121 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_split box_1010111 true check_10101110 check_10101111

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw484 := cornerPower qLo qHi (18269589/16777216:ℚ) (11446104044733,11446104044746) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (15284843/16777216:ℚ) (8627284876898,8627284876910) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (5686677/16777216:ℚ) (1800061751914,1800061751938) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw484,pw485,pw486,pw486]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt89 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw487 := cornerPower qLo qHi (14987913/16777216:ℚ) (8363162699058,8363162699071) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (14372215/16777216:ℚ) (7825220027506,7825220027522) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (2405001/16777216:ℚ) (460169985679,460169985691) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (6599305/16777216:ℚ) (2278971050521,2278971050547) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw66,pw31,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (2239199/2097152:ℚ) (11094620284976,11094620284986) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (1430817/2097152:ℚ) (5455362398298,5455362398323) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (142047/2097152:ℚ) (140237855815,140237855822) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (666335/2097152:ℚ) (1624755733923,1624755733946) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw75,pw31,![pw491,pw492,pw493,pw494]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw55.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt126 pt124 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw495 := cornerPower qLo qHi (5298817/4194304:ℚ) (14484510871003,14484510871042) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (3089791/4194304:ℚ) (6160651727602,6160651727625) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (1104513/4194304:ℚ) (1206511734163,1206511734184) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw495,pw496,pw497,pw497]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw39.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt125 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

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

private def box_110000000000000 : RayRectangle := box_11000000000000.half true false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half false false

private def pw498 := cornerPower qLo qHi (264401403/536870912:ℚ) (3254286889066,3254286889094) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (276663813/536870912:ℚ) (3496725443406,3496725443433) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (256012795/536870912:ℚ) (3092167832494,3092167832521) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw177,pw177,![pw498,pw499,pw499,pw500]⟩

private theorem check_1100000000000000 : CornerCheck form profiles criticalQ box_1100000000000000 :=
  cornerCheck_leaf box_1100000000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt101 pt63 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half false true

private def pw501 := cornerPower qLo qHi (133663541/268435456:ℚ) (3311545246836,3311545246864) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (136869067/268435456:ℚ) (3438299258100,3438299258128) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (138966219/268435456:ℚ) (3522172826628,3522172826656) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (127372085/268435456:ℚ) (3067917186324,3067917186352) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw159,pw177,![pw501,pw502,pw503,pw504]⟩

private theorem check_1100000000000001 : CornerCheck form profiles criticalQ box_1100000000000001 :=
  cornerCheck_leaf box_1100000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt129 pt64 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_110000000000000 : CornerCheck form profiles criticalQ box_110000000000000 :=
  cornerCheck_split box_110000000000000 false check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half true true

private def pw505 := cornerPower qLo qHi (135304379/268435456:ℚ) (3376208317966,3376208317994) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (137325381/268435456:ℚ) (3456485553378,3456485553406) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (126915771/268435456:ℚ) (3050515287823,3050515287850) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw159,pw159,![pw505,pw506,pw506,pw507]⟩

private theorem check_110000000000001 : CornerCheck form profiles criticalQ box_110000000000001 :=
  cornerCheck_leaf box_110000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt103 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11000000000000 : CornerCheck form profiles criticalQ box_11000000000000 :=
  cornerCheck_split box_11000000000000 true check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw508 := cornerPower qLo qHi (138586055/268435456:ℚ) (3506913209446,3506913209473) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (138238009/268435456:ℚ) (3492964247503,3492964247531) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (134043705/268435456:ℚ) (3326485869455,3326485869482) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (126003143/268435456:ℚ) (3015821228223,3015821228250) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw159,pw13,![pw508,pw509,pw510,pw511]⟩

private theorem check_11000000000001 : CornerCheck form profiles criticalQ box_11000000000001 :=
  cornerCheck_leaf box_11000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt104 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def pw512 := cornerPower qLo qHi (69115029/134217728:ℚ) (3492645827671,3492645827699) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (67199851/134217728:ℚ) (3340499210312,3340499210340) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (69297003/134217728:ℚ) (3507232108711,3507232108738) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (62823573/134217728:ℚ) (3002327549113,3002327549141) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw13,pw159,![pw512,pw513,pw514,pw515]⟩

private theorem check_11000000000010 : CornerCheck form profiles criticalQ box_11000000000010 :=
  cornerCheck_leaf box_11000000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt131 pt66 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def pw516 := cornerPower qLo qHi (70755867/134217728:ℚ) (3624977008167,3624977008195) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (67656165/134217728:ℚ) (3376522778098,3376522778126) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (62367259/134217728:ℚ) (2967837509802,2967837509829) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw516,pw517,pw517,pw518]⟩

private theorem check_11000000000011 : CornerCheck form profiles criticalQ box_11000000000011 :=
  cornerCheck_leaf box_11000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half true false

private def pw519 := cornerPower qLo qHi (141867731/268435456:ℚ) (3639441309240,3639441309268) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (139150637/268435456:ℚ) (3529584089626,3529584089654) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (130762029/268435456:ℚ) (3198334789995,3198334790023) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (125090515/268435456:ℚ) (2981273851205,2981273851233) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw159,pw400,![pw519,pw520,pw521,pw522]⟩

private theorem check_11000000000100 : CornerCheck form profiles criticalQ box_11000000000100 :=
  cornerCheck_leaf box_11000000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt107 pt132 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11000000000101 : RayRectangle := box_1100000000010.half true true

private def pw523 := cornerPower qLo qHi (145149407/268435456:ℚ) (3773774991253,3773774991281) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (140063265/268435456:ℚ) (3566344694792,3566344694820) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (127480353/268435456:ℚ) (3072051433375,3072051433403) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (124177887/268435456:ℚ) (2946873599988,2946873600015) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw159,pw30,![pw523,pw524,pw525,pw526]⟩

private theorem check_11000000000101 : CornerCheck form profiles criticalQ box_11000000000101 :=
  cornerCheck_leaf box_11000000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt108 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1100000000010 : CornerCheck form profiles criticalQ box_1100000000010 :=
  cornerCheck_split box_1100000000010 true check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pw527 := cornerPower qLo qHi (74037543/134217728:ℚ) (3895044649626,3895044649653) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (68568793/134217728:ℚ) (3448996737102,3448996737130) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (64374489/134217728:ℚ) (3120647149954,3120647149982) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (61454631/134217728:ℚ) (2899299780608,2899299780635) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw527,pw528,pw529,pw530]⟩

private theorem check_1100000000011 : CornerCheck form profiles criticalQ box_1100000000011 :=
  cornerCheck_leaf box_1100000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt136 pt134 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half false false

private def pw531 := cornerPower qLo qHi (137874061/268435456:ℚ) (3478399923677,3478399923705) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (130561395/268435456:ℚ) (3190560319632,3190560319659) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (143144307/268435456:ℚ) (3691483652864,3691483652892) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (125291149/268435456:ℚ) (2988856215638,2988856215665) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw400,pw75,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower qLo qHi (141155737/268435456:ℚ) (3610533976736,3610533976764) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (131474023/268435456:ℚ) (3225980526380,3225980526407) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (139862631/268435456:ℚ) (3558251116634,3558251116661) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (124378521/268435456:ℚ) (2954423581744,2954423581771) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw400,pw159,![pw535,pw536,pw537,pw538]⟩

private theorem check_11000000001000 : CornerCheck form profiles criticalQ box_11000000001000 :=
  cornerCheck_leaf box_11000000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt133 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11000000001001 : RayRectangle := box_1100000000100.half false true

private def pw539 := cornerPower qLo qHi (18010177/33554432:ℚ) (3729860208519,3729860208547) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (16068543/33554432:ℚ) (3112942970919,3112942970946) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (17641407/33554432:ℚ) (3609541548718,3609541548746) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (15388737/33554432:ℚ) (2906804583457,2906804583484) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw30,pw159,![pw539,pw540,pw541,pw542]⟩

private theorem check_11000000001001 : CornerCheck form profiles criticalQ box_11000000001001 :=
  cornerCheck_leaf box_11000000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt69 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1100000000100 : CornerCheck form profiles criticalQ box_1100000000100 :=
  cornerCheck_split box_1100000000100 false check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def pw543 := cornerPower qLo qHi (36840773/67108864:ℚ) (3865402194830,3865402194858) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (32365243/67108864:ℚ) (3148043805357,3148043805384) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (34462395/67108864:ℚ) (3477421059275,3477421059303) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (30549317/67108864:ℚ) (2872725176899,2872725176926) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw543,pw544,pw545,pw546]⟩

private theorem check_1100000000101 : CornerCheck form profiles criticalQ box_1100000000101 :=
  cornerCheck_leaf box_1100000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt134 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw547 := cornerPower qLo qHi (38481611/67108864:ℚ) (4141801959818,4141801959846) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (32821557/67108864:ℚ) (3218680182888,3218680182915) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (30093003/67108864:ℚ) (2805012511843,2805012511870) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw547,pw548,pw548,pw549]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt137 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half true false

private def box_1100000001000 : RayRectangle := box_110000000100.half false false

private def box_11000000010000 : RayRectangle := box_1100000001000.half false false

private def pw550 := cornerPower qLo qHi (287373135/536870912:ℚ) (3713672487960,3713672487988) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (283052209/536870912:ℚ) (3625560475537,3625560475565) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (253692081/536870912:ℚ) (3047859278569,3047859278596) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (249624399/536870912:ℚ) (2970767520146,2970767520173) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw177,pw30,![pw550,pw551,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (300499839/536870912:ℚ) (3986105842505,3986105842533) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (286702721/536870912:ℚ) (3699950312394,3699950312422) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (240565377/536870912:ℚ) (2801714139141,2801714139168) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (245973887/536870912:ℚ) (2902204641725,2902204641752) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw177,pw418,![pw554,pw555,pw556,pw557]⟩

private theorem check_11000000010000 : CornerCheck form profiles criticalQ box_11000000010000 :=
  cornerCheck_leaf box_11000000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt114 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11000000010001 : RayRectangle := box_1100000001000.half false true

private def pw558 := cornerPower qLo qHi (151712759/268435456:ℚ) (4047791406081,4047791406109) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (141888521/268435456:ℚ) (3640286672156,3640286672183) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (120917001/268435456:ℚ) (2825167863189,2825167863216) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (122352631/268435456:ℚ) (2878516270901,2878516270928) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw159,pw418,![pw558,pw559,pw560,pw561]⟩

private theorem check_11000000010001 : CornerCheck form profiles criticalQ box_11000000010001 :=
  cornerCheck_leaf box_11000000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt144 pt136 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1100000001000 : CornerCheck form profiles criticalQ box_1100000001000 :=
  cornerCheck_split box_1100000001000 false check_11000000010000 check_11000000010001

private def box_1100000001001 : RayRectangle := box_110000000100.half false true

private def pw562 := cornerPower qLo qHi (77319219/134217728:ℚ) (4172207883217,4172207883245) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (69481421/134217728:ℚ) (3522037167699,3522037167726) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (61092813/134217728:ℚ) (2872291399352,2872291399379) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (60542003/134217728:ℚ) (2831354871863,2831354871890) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw13,pw418,![pw562,pw563,pw564,pw565]⟩

private theorem check_1100000001001 : CornerCheck form profiles criticalQ box_1100000001001 :=
  cornerCheck_leaf box_1100000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt145 pt137 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_110000000100 : CornerCheck form profiles criticalQ box_110000000100 :=
  cornerCheck_split box_110000000100 false check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half true true

private def pw566 := cornerPower qLo qHi (80600895/134217728:ℚ) (4456340073221,4456340073248) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (70394049/134217728:ℚ) (3595640969718,3595640969746) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (57811137/134217728:ℚ) (2631620722618,2631620722645) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (59629375/134217728:ℚ) (2764006476460,2764006476487) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw13,pw46,![pw566,pw567,pw568,pw569]⟩

private theorem check_110000000101 : CornerCheck form profiles criticalQ box_110000000101 :=
  cornerCheck_leaf box_110000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_split box_11000000010 true check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def pw570 := cornerPower qLo qHi (41763287/67108864:ℚ) (4715428447633,4715428447660) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (33734185/67108864:ℚ) (3361680093334,3361680093362) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (29539881/67108864:ℚ) (2723736542817,2723736542844) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (29180375/67108864:ℚ) (2671384911986,2671384912012) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw30,pw46,![pw570,pw571,pw572,pw573]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt147 pt142 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def pw574 := cornerPower qLo qHi (9941613/16777216:ℚ) (4363114392517,4363114392544) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (7359891/16777216:ℚ) (2709090574243,2709090574269) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (8932755/16777216:ℚ) (3682486172377,3682486172405) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (7320173/16777216:ℚ) (2685955443133,2685955443160) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw46,pw13,![pw574,pw575,pw576,pw577]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt141 pt72 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private def pw578 := cornerPower qLo qHi (20703645/33554432:ℚ) (4651879784942,4651879784969) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (14947939/33554432:ℚ) (2775945770269,2775945770296) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (17045091/33554432:ℚ) (3418081242889,3418081242917) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (14412189/33554432:ℚ) (2619914711839,2619914711865) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw46,pw30,![pw578,pw579,pw580,pw581]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt142 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw582 := cornerPower qLo qHi (22344483/33554432:ℚ) (5249621426362,5249621426388) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (15404253/33554432:ℚ) (2911451230212,2911451230239) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (13955875/33554432:ℚ) (2489663579249,2489663579275) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw46,pw46,![pw582,pw583,pw583,pw584]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt148 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def pw585 := cornerPower qLo qHi (87164247/134217728:ℚ) (5045041025290,5045041025317) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (72219305/134217728:ℚ) (3744526571060,3744526571088) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (51247785/134217728:ℚ) (2174062613671,2174062613696) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (57804119/134217728:ℚ) (2631114398376,2631114398402) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw13,pw448,![pw585,pw586,pw587,pw588]⟩

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_leaf box_11000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt119 pt147 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw589 := cornerPower qLo qHi (45044963/67108864:ℚ) (5316057292475,5316057292501) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (34646813/67108864:ℚ) (3506961218121,3506961218149) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (26258205/67108864:ℚ) (2259978148433,2259978148458) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (28267747/67108864:ℚ) (2540180070611,2540180070637) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw30,pw448,![pw589,pw590,pw591,pw592]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt152 pt148 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def pw593 := cornerPower qLo qHi (48326639/67108864:ℚ) (5942852813879,5942852813903) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (35559441/67108864:ℚ) (3654498418906,3654498418934) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (22976529/67108864:ℚ) (1828972361770,1828972361794) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (27355119/67108864:ℚ) (2411430157858,2411430157884) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw30,pw66,![pw593,pw594,pw595,pw596]⟩

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_leaf box_1100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt120 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw597 := cornerPower qLo qHi (25626159/33554432:ℚ) (6523102236662,6523102236684) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (16316881/33554432:ℚ) (3189539904931,3189539904959) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (12122577/33554432:ℚ) (1991594875702,1991594875727) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (13043247/33554432:ℚ) (2236599245951,2236599245977) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw46,pw66,![pw597,pw598,pw599,pw600]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt154 pt151 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pw601 := cornerPower qLo qHi (5907331/8388608:ℚ) (5736043538358,5736043538382) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (3005565/8388608:ℚ) (1965536583536,1965536583560) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (4578429/8388608:ℚ) (3829984321449,3829984321477) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (3285891/8388608:ℚ) (2263924914671,2263924914697) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw66,pw30,![pw601,pw602,pw603,pw604]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt150 pt75 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pw605 := cornerPower qLo qHi (12635081/16777216:ℚ) (6380059969019,6380059969041) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (6239287/16777216:ℚ) (2085086088097,2085086088122) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (8336439/16777216:ℚ) (3300536720941,3300536720968) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (6343625/16777216:ℚ) (2140620817507,2140620817532) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw66,pw46,![pw605,pw606,pw607,pw608]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt151 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw609 := cornerPower qLo qHi (14275919/16777216:ℚ) (7742283205303,7742283205319) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (6695601/16777216:ℚ) (2331902488834,2331902488860) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (5887311/16777216:ℚ) (1901754402116,1901754402140) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw609,pw610,pw610,pw611]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt155 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def pw612 := cornerPower qLo qHi (28907835/33554432:ℚ) (7895843345656,7895843345671) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (17229509/33554432:ℚ) (3476880990052,3476880990080) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (8840901/33554432:ℚ) (1207550047398,1207550047418) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (12130619/33554432:ℚ) (1993689341916,1993689341941) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw46,pw470,![pw612,pw613,pw614,pw615]⟩

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt123 pt155 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw616 := cornerPower qLo qHi (32189511/33554432:ℚ) (9362986328339,9362986328346) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (18142137/33554432:ℚ) (3773267694264,3773267694291) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (5559225/33554432:ℚ) (578846334899,578846334913) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (11217991/33554432:ℚ) (1761244616204,1761244616227) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw46,pw47,![pw616,pw617,pw618,pw619]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt124 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw620 := cornerPower qLo qHi (17557595/16777216:ℚ) (10747199042069,10747199042077) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (7608229/16777216:ℚ) (2855395767513,2855395767540) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (3413925/16777216:ℚ) (801774881479,801774881495) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (4974683/16777216:ℚ) (1456169532967,1456169532989) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw66,pw47,![pw620,pw621,pw622,pw623]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt160 pt158 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw624 := cornerPower qLo qHi (1945095/2097152:ℚ) (8875422085824,8875422085834) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (414201/2097152:ℚ) (764755609600,764755609616) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (1200633/2097152:ℚ) (4131340256038,4131340256065) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (634375/2097152:ℚ) (1502984741343,1502984741365) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw47,pw46,![pw624,pw625,pw626,pw627]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt157 pt78 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw628 := cornerPower qLo qHi (8600799/8388608:ℚ) (10403874305882,10403874305888) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (1884961/8388608:ℚ) (938274853545,938274853563) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (3982113/8388608:ℚ) (3070037398050,3070037398078) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (2309343/8388608:ℚ) (1294498930952,1294498930972) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw47,pw66,![pw628,pw629,pw630,pw631]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt158 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def pw632 := cornerPower qLo qHi (10241637/8388608:ℚ) (13720935509848,13720935509881) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (2341275/8388608:ℚ) (1322983383700,1322983383721) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (1853029/8388608:ℚ) (913207380767,913207380785) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw632,pw633,pw633,pw634]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt161 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw635 := cornerPower qLo qHi (20839271/16777216:ℚ) (14100815556274,14100815556309) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (8520857/16777216:ℚ) (3417007975480,3417007975508) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (132249/16777216:ℚ) (4637722800,4637722803) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (4062055/16777216:ℚ) (1056097843039,1056097843057) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw66,pw31,![pw635,pw636,pw637,pw638]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt127 pt161 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw639 := cornerPower qLo qHi (24120947/16777216:ℚ) (17779031688700,17779031688771) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (9433485/16777216:ℚ) (4014983087852,4014983087880) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (3149427/16777216:ℚ) (705575039466,705575039481) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw639,pw640,pw641,pw641]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt128 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def pw642 := cornerPower qLo qHi (13523313/8388608:ℚ) (21316232300403,21316232300515) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (3253903/8388608:ℚ) (2229093192940,2229093192965) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (940401/8388608:ℚ) (311665249878,311665249888) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw642,pw643,pw644,pw644]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt166 pt164 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw645 := cornerPower qLo qHi (5763239/4194304:ℚ) (16547617921768,16547617921827) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (520359/4194304:ℚ) (365980887127,365980887138) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (2625369/4194304:ℚ) (4758919849706,4758919849733) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw645,pw646,pw647,pw646]⟩

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_leaf box_11100 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt163 pt82 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half true true

private def pw648 := cornerPower qLo qHi (3291829/2097152:ℚ) (20433714435377,20433714435478) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (146101/2097152:ℚ) (146634203302,146634203309) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (902475/2097152:ℚ) (2627816812076,2627816812103) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw648,pw649,pw650,pw649]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pw651 := cornerPower qLo qHi (514031/262144:ℚ) (29075106560606,29075106560818) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (10257/262144:ℚ) (58767101108,58767101113) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw651,pw652,pw652,pw652]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt167 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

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
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaSeamLowBoxChart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(43/160:ℚ), (39/160:ℚ), (39/160:ℚ), (39/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (37/160:ℚ), (37/160:ℚ)], ![(43/160:ℚ), (43/160:ℚ), (43/160:ℚ), (31/160:ℚ)], ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(333366723/1000000000:ℚ), (13332601/40000000:ℚ), (83329563/250000000:ℚ)], ![(82956159/250000000:ℚ), (13371129/40000000:ℚ), (333897139/1000000000:ℚ)], ![(332052297/1000000000:ℚ), (166202189/500000000:ℚ), (13421733/40000000:ℚ)], ![(333186949/1000000000:ℚ), (83452073/250000000:ℚ), (333004759/1000000000:ℚ)], ![(329016593/1000000000:ℚ), (167819649/500000000:ℚ), (335344109/1000000000:ℚ)], ![(330226273/1000000000:ℚ), (166213041/500000000:ℚ), (67469529/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaSeamLowBoxChart2.center x y,?_⟩
  intro j
  have H := HlawkaSeamLowBoxChart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

