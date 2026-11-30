-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_00_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:21.078863+00:00
-- url     : https://prove2.me/submissions/ee23279c-2553-41d4-9bc0-fb786f712a48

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

namespace HlawkaCompactBox00Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-525099/2097152:ℚ), (427349/4194304:ℚ), (165759/2097152:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)] ![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)],
  cornerProfileOf 2 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)],
  cornerProfileOf 2 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)],
  cornerProfileOf 2 ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)] ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)] ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)] ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)] ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)] ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (5148671/8388608:ℚ) (4613135983424,4613135983451) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (11628545/8388608:ℚ) (16780461982866,16780461982927) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (6530387/16777216:ℚ) (2241364649205,2241364649230) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (14918995/16777216:ℚ) (8302293695584,8302293695597) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (18635437/16777216:ℚ) (11811511870169,11811511870186) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (631605/2097152:ℚ) (1492596263069,1492596263091) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1680181/2097152:ℚ) (7037356858712,7037356858732) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2514123/2097152:ℚ) (13329881142617,13329881142646) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (1285885/16777216:ℚ) (170587094617,170587094624) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (9674493/16777216:ℚ) (4178771759406,4178771759433) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15491331/16777216:ℚ) (8812738960656,8812738960666) (by decide +kernel)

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

private def pw16 := cornerPower qLo qHi (345429/2097152:ℚ) (573514836107,573514836121) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (2442581/2097152:ℚ) (12733703575378,12733703575402) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1751723/2097152:ℚ) (7518171624987,7518171625004) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (1240535/8388608:ℚ) (483451525619,483451525632) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (7148073/8388608:ℚ) (7759677040289,7759677040305) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2953769/8388608:ℚ) (1912120705241,1912120705265) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (5434839/8388608:ℚ) (5026080841583,5026080841609) (by decide +kernel)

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

private def pw23 := cornerPower qLo qHi (95831/8388608:ℚ) (8350478848,8350478851) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8292777/8388608:ℚ) (9819540700411,9819540700415) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8484439/8388608:ℚ) (10181669290283,10181669290287) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (3958617/16777216:ℚ) (1013792112315,1013792112333) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (4429991/16777216:ℚ) (1211683402483,1211683402503) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (12818599/16777216:ℚ) (6527556481699,6527556481721) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (12347225/16777216:ℚ) (6151221943095,6151221943118) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw30 := cornerPower qLo qHi (1195185/33554432:ℚ) (50637868878,50637868883) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (23970639/33554432:ℚ) (5867918638067,5867918638091) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (15582031/33554432:ℚ) (2964886381634,2964886381661) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (26361009/33554432:ℚ) (6822054237664,6822054237685) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (668183/8388608:ℚ) (181322607608,181322607616) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3526121/8388608:ℚ) (2531813447427,2531813447453) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5623273/8388608:ℚ) (5305066758590,5305066758615) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (6959639/8388608:ℚ) (7437971152868,7437971152886) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (6439687/33554432:ℚ) (730741794885,730741794901) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (18726137/33554432:ℚ) (3967585657553,3967585657581) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (23216903/33554432:ℚ) (5578176020565,5578176020590) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw38,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def pw43 := cornerPower qLo qHi (5103321/16777216:ℚ) (1516300129412,1516300129435) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (11673895/16777216:ℚ) (5628101056696,5628101056720) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (7479591/16777216:ℚ) (2779255757985,2779255758012) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (9297625/16777216:ℚ) (3923722083304,3923722083332) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw41.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw47 := cornerPower qLo qHi (11684189/33554432:ℚ) (1878656333441,1878656333465) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (13481635/33554432:ℚ) (2356911292539,2356911292565) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (21870243/33554432:ℚ) (5074127342576,5074127342602) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (20072797/33554432:ℚ) (4429230676278,4429230676305) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw47,pw48,pw49,pw50]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt10 pt7 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw51 := cornerPower qLo qHi (16646329/67108864:ℚ) (1097403558355,1097403558374) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (42073927/67108864:ℚ) (4771140052982,4771140053009) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33685319/67108864:ℚ) (3353965236594,3353965236621) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (41812153/67108864:ℚ) (4724176287916,4724176287943) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (4530969/16777216:ℚ) (1255749932046,1255749932066) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (8051943/16777216:ℚ) (3123802132158,3123802132185) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (10149095/16777216:ℚ) (4508317038322,4508317038350) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (10822425/16777216:ℚ) (4991494208561,4991494208588) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (21890831/67108864:ℚ) (1693900070549,1693900070572) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (36829425/67108864:ℚ) (3863515224188,3863515224216) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (38668047/67108864:ℚ) (4173651224305,4173651224332) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw59,pw60,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw63.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw64 := cornerPower qLo qHi (12828893/33554432:ℚ) (2178622251078,2178622251103) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (20725539/33554432:ℚ) (4659679164606,4659679164633) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16531235/33554432:ℚ) (3256205838779,3256205838806) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (17023197/33554432:ℚ) (3411125172875,3411125172903) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw64,pw65,pw66,pw67]⟩

private def gap5Cap : ℚ := pw62.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt11 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw68 := cornerPower qLo qHi (27135333/67108864:ℚ) (2380794149266,2380794149292) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (31584923/67108864:ℚ) (3028598276243,3028598276270) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (39973531/67108864:ℚ) (4399180168792,4399180168819) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (35523941/67108864:ℚ) (3648717546937,3648717546965) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw68,pw69,pw70,pw71]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt15 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw72 := cornerPower qLo qHi (12256541/33554432:ℚ) (2026590396128,2026590396153) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (17103587/33554432:ℚ) (3436691986039,3436691986067) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (19200739/33554432:ℚ) (4128140352067,4128140352094) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (18547997/33554432:ℚ) (3907930648958,3907930648986) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (28280037/67108864:ℚ) (2541930720909,2541930720936) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (38828827/67108864:ℚ) (4201189862736,4201189862764) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (34634523/67108864:ℚ) (3504989733094,3504989733121) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32474341/67108864:ℚ) (3164879282883,3164879282910) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw62,pw15,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw81.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw81 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw82 := cornerPower qLo qHi (52793119/134217728:ℚ) (2278880671164,2278880671189) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (73036001/134217728:ℚ) (3811863743700,3811863743728) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (69570335/134217728:ℚ) (3529183395768,3529183395796) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw82,pw83,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (58037621/134217728:ℚ) (2647980047716,2647980047743) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (67791499/134217728:ℚ) (3387234077503,3387234077531) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (76180107/134217728:ℚ) (4075205003399,4075205003427) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (66426229/134217728:ℚ) (3279752364735,3279752364763) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw62,![pw85,pw86,pw87,pw88]⟩

private def gap7Cap : ℚ := pw80.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw89 := cornerPower qLo qHi (27707685/67108864:ℚ) (2460875645044,2460875645070) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (35206875/67108864:ℚ) (3597236052340,3597236052368) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (37304027/67108864:ℚ) (3942722878910,3942722878937) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (33999141/67108864:ℚ) (3403624528957,3403624528985) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (59182325/134217728:ℚ) (2731234733348,2731234733375) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (75035403/134217728:ℚ) (3978576961828,3978576961856) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (70841099/134217728:ℚ) (3631900376367,3631900376395) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (63376629/134217728:ℚ) (3044326551168,3044326551196) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw80,pw15,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw98.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw99 := cornerPower qLo qHi (114597695/268435456:ℚ) (2594755422149,2594755422175) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (145449153/268435456:ℚ) (3786134331360,3786134331388) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (131374911/268435456:ℚ) (3222126885472,3222126885499) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw99,pw100,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (119842197/268435456:ℚ) (2785469444274,2785469444301) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (140204651/268435456:ℚ) (3572052283310,3572052283337) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (148593259/268435456:ℚ) (3916670255297,3916670255325) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (128230805/268435456:ℚ) (3100764107766,3100764107793) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw80,![pw102,pw103,pw104,pw105]⟩

private def gap9Cap : ℚ := pw97.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def pw106 := cornerPower qLo qHi (58609973/134217728:ℚ) (2689488493201,2689488493227) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (71413451/134217728:ℚ) (3678518495610,3678518495638) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (73510603/134217728:ℚ) (3851198171371,3851198171399) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (64901429/134217728:ℚ) (3161230544284,3161230544311) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw97,pw80,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (120986901/268435456:ℚ) (2827756829953,2827756829980) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (147448555/268435456:ℚ) (3868955861945,3868955861973) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (143254251/268435456:ℚ) (3695978500084,3695978500112) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (125181205/268435456:ℚ) (2984700329269,2984700329297) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw97,pw15,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw115.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw115 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def pw116 := cornerPower qLo qHi (1931393/4194304:ℚ) (2925510529953,2925510529980) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (2262911/4194304:ℚ) (3760469289475,3760469289503) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw116,pw117,pw117,pw116]⟩

private def gap11Cap : ℚ := pw114.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw114 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_leaf box_0011111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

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

private def pw118 := cornerPower qLo qHi (1359041/4194304:ℚ) (1676007702398,1676007702421) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (4932415/4194304:ℚ) (12929475061490,12929475061516) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (3456193/4194304:ℚ) (7358088578777,7358088578795) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw118,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (9203119/16777216:ℚ) (3860697540118,3860697540146) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (814511/16777216:ℚ) (82725595897,82725595902) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (15962705/16777216:ℚ) (9241523207151,9241523207159) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw121,pw122,pw123,pw121]⟩

private def gap12Cap : ℚ := pw13.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw124 := cornerPower qLo qHi (1645217/4194304:ℚ) (2268887936034,2268887936059) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (451935/4194304:ℚ) (292695305969,292695305979) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3597663/4194304:ℚ) (7841136432750,7841136432766) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2693793/4194304:ℚ) (4956995799712,4956995799739) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (16928691/33554432:ℚ) (3381159184477,3381159184505) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (8237133/33554432:ℚ) (1079479451095,1079479451114) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (25014349/33554432:ℚ) (6277996870828,6277996870851) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw128,pw129,pw130,pw128]⟩

private def gap13Cap : ℚ := pw41.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt12 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw131 := cornerPower qLo qHi (1788305/4194304:ℚ) (2589511568567,2589511568593) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1357423/4194304:ℚ) (1672846227906,1672846227929) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2930287/4194304:ℚ) (5664251035570,5664251035595) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2312593/4194304:ℚ) (3892162730357,3892162730385) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (32379835/67108864:ℚ) (3150293652273,3150293652300) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (26340421/67108864:ℚ) (2271203808919,2271203808944) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (43117637/67108864:ℚ) (4960085720632,4960085720658) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw135,pw136,pw137,pw135]⟩

private def gap14Cap : ℚ := pw62.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt17 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw138 := cornerPower qLo qHi (1859849/4194304:ℚ) (2755620626327,2755620626354) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1810167/4194304:ℚ) (2639865411978,2639865412005) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2596599/4194304:ℚ) (4676528701778,4676528701805) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2121993/4194304:ℚ) (3396129980570,3396129980598) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (63282123/134217728:ℚ) (3037134529639,3037134529666) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (62546997/134217728:ℚ) (2981405269081,2981405269108) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (79324213/134217728:ℚ) (4344982676069,4344982676096) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw142,pw143,pw144,pw142]⟩

private def gap15Cap : ℚ := pw80.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt21 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw145 := cornerPower qLo qHi (1895621/4194304:ℚ) (2840096720342,2840096720369) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2036539/4194304:ℚ) (3181931282734,3181931282762) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2429755/4194304:ℚ) (4209296130473,4209296130501) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2026693/4194304:ℚ) (3157583359336,3157583359364) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (125086699/268435456:ℚ) (2981129705744,2981129705771) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (134960149/268435456:ℚ) (3362604472305,3362604472333) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (151737365/268435456:ℚ) (4048831988849,4048831988877) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw149,pw150,pw151,pw149]⟩

private def gap16Cap : ℚ := pw97.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_leaf box_010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt25 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def pw152 := cornerPower qLo qHi (1913507/4194304:ℚ) (2882686868211,2882686868238) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2149725/4194304:ℚ) (3466744570744,3466744570771) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2346333/4194304:ℚ) (3982548784946,3982548784974) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1979043/4194304:ℚ) (3040729755632,3040729755659) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw97,pw80,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (126231403/268435456:ℚ) (3024484920315,3024484920342) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (142204053/268435456:ℚ) (3653125726024,3653125726052) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (146398357/268435456:ℚ) (3825370879439,3825370879467) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (122037099/268435456:ℚ) (2866759448416,2866759448444) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw97,pw15,![pw156,pw157,pw158,pw159]⟩

private def gap17Cap : ℚ := pw114.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw114 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101010 : CornerCheck form profiles criticalQ box_0101010101010 :=
  cornerCheck_leaf box_0101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt28 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def pw160 := cornerPower qLo qHi (64426827/134217728:ℚ) (3124669410829,3124669410856) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (69790901/134217728:ℚ) (3546933873362,3546933873390) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (73985205/134217728:ℚ) (3890681433308,3890681433335) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (60232523/134217728:ℚ) (2808449421539,2808449421566) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw80,pw15,![pw160,pw161,pw162,pw163]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw115.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw115 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101011 : CornerCheck form profiles criticalQ box_0101010101011 :=
  cornerCheck_leaf box_0101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw164 := cornerPower qLo qHi (130331201/268435456:ℚ) (3181649018879,3181649018906) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (129715647/268435456:ℚ) (3157864833355,3157864833383) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (154881471/268435456:ℚ) (4182605463137,4182605463165) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (121942593/268435456:ℚ) (2863241581855,2863241581882) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw62,pw80,![pw164,pw165,pw166,pw167]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw98.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010110 : CornerCheck form profiles criticalQ box_010101010110 :=
  cornerCheck_leaf box_010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt38 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def pw168 := cornerPower qLo qHi (33524539/67108864:ℚ) (3328627850899,3328627850927) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (33584325/67108864:ℚ) (3338041268579,3338041268606) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (37778629/67108864:ℚ) (4022522223872,4022522223899) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (29330235/67108864:ℚ) (2693162095614,2693162095641) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw62,pw15,![pw168,pw169,pw170,pw171]⟩

private theorem check_010101010111 : CornerCheck form profiles criticalQ box_010101010111 :=
  cornerCheck_leaf box_010101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw172 := cornerPower qLo qHi (68526625/134217728:ℚ) (3445635569692,3445635569720) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (57302495/134217728:ℚ) (2595017224124,2595017224151) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (82468319/134217728:ℚ) (4621089584697,4621089584724) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (60138017/134217728:ℚ) (2801468471424,2801468471451) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw41,pw62,![pw172,pw173,pw174,pw175]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw81.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw81 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt34 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw176 := cornerPower qLo qHi (18073395/33554432:ℚ) (3750632276722,3750632276750) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (15481037/33554432:ℚ) (2934486370580,2934486370607) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (19675341/33554432:ℚ) (4291033548335,4291033548363) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (13879091/33554432:ℚ) (2467987868187,2467987868213) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw176,pw177,pw178,pw179]⟩

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_leaf box_0101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw180 := cornerPower qLo qHi (37624337/67108864:ℚ) (3996514923144,3996514923172) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (21095919/67108864:ℚ) (1597449976252,1597449976275) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (46261743/67108864:ℚ) (5545449997936,5545449997961) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (29235729/67108864:ℚ) (2679421180299,2679421180326) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw180,pw181,pw182,pw183]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw63.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt32 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def pw184 := cornerPower qLo qHi (79015629/134217728:ℚ) (4318223053411,4318223053439) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (46813491/134217728:ℚ) (1883547469245,1883547469269) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (88756531/134217728:ℚ) (5191891135978,5191891136003) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (53849805/134217728:ℚ) (2351597894529,2351597894555) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw62,![pw184,pw185,pw186,pw187]⟩

private theorem check_010101110 : CornerCheck form profiles criticalQ box_010101110 :=
  cornerCheck_leaf box_010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_010101111 : RayRectangle := box_01010111.half true true

private def pw188 := cornerPower qLo qHi (10347823/16777216:ℚ) (4649031474792,4649031474819) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6429393/16777216:ℚ) (2186673755389,2186673755415) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (10623697/16777216:ℚ) (4847003712023,4847003712049) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (6153519/16777216:ℚ) (2039840074916,2039840074941) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw188,pw189,pw190,pw191]⟩

private theorem check_010101111 : CornerCheck form profiles criticalQ box_010101111 :=
  cornerCheck_leaf box_010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def pw192 := cornerPower qLo qHi (22173193/33554432:ℚ) (5185981040736,5185981040762) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (2992631/33554432:ℚ) (216905247944,216905247953) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (28158455/33554432:ℚ) (7573894655598,7573894655615) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (13784585/33554432:ℚ) (2441405494411,2441405494437) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw192,pw193,pw194,pw195]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt30 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw196 := cornerPower qLo qHi (48113341/67108864:ℚ) (5901333247087,5901333247111) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (10606915/67108864:ℚ) (537208193827,537208193841) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (52549955/67108864:ℚ) (6786799727187,6786799727207) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (22947517/67108864:ℚ) (1825313391048,1825313391072) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw196,pw197,pw198,pw199]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt46 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half true true

private def box_01011110 : RayRectangle := box_0101111.half false false

private def pw200 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (42868839/67108864:ℚ) (4914799513337,4914799513364) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15851417/67108864:ℚ) (1015512571700,1015512571719) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (49405849/67108864:ℚ) (6154568041443,6154568041466) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (26091623/67108864:ℚ) (2237296272185,2237296272211) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw200,pw41,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (23317897/33554432:ℚ) (5616684321951,5616684321976) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (10236535/33554432:ℚ) (1523344829297,1523344829319) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (22819447/33554432:ℚ) (5427580945949,5427580945974) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (10734985/33554432:ℚ) (1642575222808,1642575222831) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw200,pw15,![pw205,pw206,pw207,pw208]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw42.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011110 : CornerCheck form profiles criticalQ box_01011110 :=
  cornerCheck_leaf box_01011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_01011111 : RayRectangle := box_0101111.half false true

private def pw209 := cornerPower qLo qHi (6485037/8388608:ℚ) (6650234291306,6650234291328) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1903571/8388608:ℚ) (952999458319,952999458337) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (6097875/8388608:ℚ) (6032046106590,6032046106614) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2290733/8388608:ℚ) (1278003918808,1278003918829) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw213.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw213 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011111 : CornerCheck form profiles criticalQ box_01011111 :=
  cornerCheck_leaf box_01011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0101111 : CornerCheck form profiles criticalQ box_0101111 :=
  cornerCheck_split box_0101111 false check_01011110 check_01011111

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

private def pw214 := cornerPower qLo qHi (5340333/8388608:ℚ) (4888264297017,4888264297044) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (11436883/8388608:ℚ) (16344217388667,16344217388724) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw214,pw214,pw215,pw214]⟩

private def pw216 := cornerPower qLo qHi (14447621/16777216:ℚ) (7890392350330,7890392350345) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (6059013/16777216:ℚ) (1990409968923,1990409968947) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (19106811/16777216:ℚ) (12288536297084,12288536297104) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw216,pw217,pw218,pw217]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw219 := cornerPower qLo qHi (32662197/33554432:ℚ) (9581837692944,9581837692949) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (7496373/33554432:ℚ) (929715267089,929715267107) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (34446667/33554432:ℚ) (10424718032795,10424718032801) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw219,pw220,pw221,pw220]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt49 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def pw222 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (27417695/33554432:ℚ) (7260537161413,7260537161432) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2251871/33554432:ℚ) (138201219857,138201219864) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (31302561/33554432:ℚ) (8957393390694,8957393390704) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (10640479/33554432:ℚ) (1619714964492,1619714964515) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw222,pw13,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (15592325/16777216:ℚ) (8903974347426,8903974347436) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1184891/16777216:ℚ) (149845047366,149845047373) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (13767803/16777216:ℚ) (7310088652354,7310088652373) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3009413/16777216:ℚ) (656508857298,656508857313) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw222,pw15,![pw227,pw228,pw229,pw230]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt53 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half false true

private def box_0111110 : RayRectangle := box_011111.half true false

private def pw231 := cornerPower qLo qHi (58602345/67108864:ℚ) (8066801175951,8066801175966) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (117911/67108864:ℚ) (429606454,429606457) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (58838167/67108864:ℚ) (8118312206351,8118312206365) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (16659305/67108864:ℚ) (1098759705183,1098759705202) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw222,pw41,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (69091349/67108864:ℚ) (10472248161554,10472248161560) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (10371093/67108864:ℚ) (518401401421,518401401435) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (65126379/67108864:ℚ) (9535843274681,9535843274687) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw41,![pw235,pw236,pw237,pw236]⟩

private def pw238 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw238.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw238 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111110 : CornerCheck form profiles criticalQ box_0111110 :=
  cornerCheck_leaf box_0111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt59 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0111111 : RayRectangle := box_011111.half true true

private def box_01111110 : RayRectangle := box_0111111.half true false

private def pw239 := cornerPower qLo qHi (120971645/134217728:ℚ) (8481575103773,8481575103785) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4857475/134217728:ℚ) (51932131356,51932131360) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (113909379/134217728:ℚ) (7710291363751,7710291363767) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (28696957/134217728:ℚ) (867194024308,867194024325) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw222,pw62,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (141949653/134217728:ℚ) (10928318523354,10928318523364) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (16120533/134217728:ℚ) (347657974218,347657974229) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (126485803/134217728:ℚ) (9102454708750,9102454708759) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw62,![pw243,pw244,pw245,pw244]⟩

private theorem check_01111110 : CornerCheck form profiles criticalQ box_01111110 :=
  cornerCheck_leaf box_01111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt61 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_01111111 : RayRectangle := box_0111111.half true true

private def box_011111110 : RayRectangle := box_01111111.half false false

private def pw246 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (131460649/134217728:ℚ) (9676381270796,9676381270801) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (5631529/134217728:ℚ) (65647123922,65647123927) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (120197591/134217728:ℚ) (8395719446337,8395719446350) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (22408745/134217728:ℚ) (585952321895,585952321909) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw246,pw62,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (33806901/33554432:ℚ) (10119517324157,10119517324161) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (252469/33554432:ℚ) (4307902127,4307902130) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (29107659/33554432:ℚ) (7982524745010,7982524745025) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (4446773/33554432:ℚ) (406322242566,406322242578) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw246,pw15,![pw251,pw252,pw253,pw254]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw238.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw238 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111110 : CornerCheck form profiles criticalQ box_011111110 :=
  cornerCheck_leaf box_011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt58 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_011111111 : RayRectangle := box_01111111.half false true

private def box_0111111110 : RayRectangle := box_011111111.half true false

private def pw255 := cornerPower qLo qHi (266688253/268435456:ℚ) (9897033921705,9897033921709) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (6641405/268435456:ℚ) (28420458643,28420458647) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (236628227/268435456:ℚ) (8188160136808,8188160136822) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (40195837/268435456:ℚ) (493113307293,493113307306) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw246,pw80,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (287666261/268435456:ℚ) (11159034425384,11159034425395) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (27619413/268435456:ℚ) (272051247514,272051247523) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (249204651/268435456:ℚ) (8888561679901,8888561679911) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw80,![pw259,pw260,pw261,pw260]⟩

private def pw262 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw262.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw262 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111111110 : CornerCheck form profiles criticalQ box_0111111110 :=
  cornerCheck_leaf box_0111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_0111111111 : RayRectangle := box_011111111.half true true

private def pw263 := cornerPower qLo qHi (1138411/1048576:ℚ) (11391524436365,11391524436378) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (89835/1048576:ℚ) (203516856901,203516856909) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (958741/1048576:ℚ) (8676551658086,8676551658097) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw263,pw264,pw265,pw264]⟩

private theorem check_0111111111 : CornerCheck form profiles criticalQ box_0111111111 :=
  cornerCheck_leaf box_0111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_011111111 : CornerCheck form profiles criticalQ box_011111111 :=
  cornerCheck_split box_011111111 true check_0111111110 check_0111111111

private theorem check_01111111 : CornerCheck form profiles criticalQ box_01111111 :=
  cornerCheck_split box_01111111 false check_011111110 check_011111111

private theorem check_0111111 : CornerCheck form profiles criticalQ box_0111111 :=
  cornerCheck_split box_0111111 true check_01111110 check_01111111

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_split box_011111 true check_0111110 check_0111111

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 false check_011110 check_011111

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

private def pw266 := cornerPower qLo qHi (1003523/16777216:ℚ) (115155756536,115155756542) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (24162301/16777216:ℚ) (17827367379756,17827367379829) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (9392131/16777216:ℚ) (3987122483076,3987122483103) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw266,pw267,pw266,pw268]⟩

private def pw269 := cornerPower qLo qHi (6248025/16777216:ℚ) (2089716268172,2089716268197) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (18917799/16777216:ℚ) (12096421770430,12096421770449) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2140583/16777216:ℚ) (382600761891,382600761903) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw269,pw270,pw271,pw269]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt68 pt5 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def pw272 := cornerPower qLo qHi (2385239/8388608:ℚ) (1362573859135,1362573859156) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (14391977/8388608:ℚ) (23526842239281,23526842239419) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw272,pw273,pw272,pw272]⟩

private def pw274 := cornerPower qLo qHi (2503745/4194304:ℚ) (4414258421658,4414258421686) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (5884863/4194304:ℚ) (17104510958022,17104510958087) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (406593/4194304:ℚ) (247537211418,247537211427) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw274,pw275,pw276,pw276]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw277 := cornerPower qLo qHi (8729095/33554432:ℚ) (1183435422431,1183435422451) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (33213945/33554432:ℚ) (9839647049227,9839647049231) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (8048121/33554432:ℚ) (1040484108377,1040484108396) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (17117703/33554432:ℚ) (3441188633715,3441188633743) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (13973597/33554432:ℚ) (2494676335210,2494676335236) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (27969443/33554432:ℚ) (7493474568462,7493474568480) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (11192227/33554432:ℚ) (1754837760352,1754837760376) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw281,pw282,pw283,pw281]⟩

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_leaf box_101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt72 pt11 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_101001 : RayRectangle := box_10100.half true true

private def pw284 := cornerPower qLo qHi (2217569/4194304:ℚ) (3641746405085,3641746405112) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (4073887/4194304:ℚ) (9548799108309,9548799108315) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (928159/4194304:ℚ) (915777749355,915777749373) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1168993/4194304:ℚ) (1320038919253,1320038919274) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw284,pw285,pw286,pw287]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt69 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw288 := cornerPower qLo qHi (24180239/67108864:ℚ) (1983149873834,1983149873859) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (51317233/67108864:ℚ) (6536202063429,6536202063451) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (26151409/67108864:ℚ) (2245427043808,2245427043833) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (32568847/67108864:ℚ) (3179489764409,3179489764437) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (29424741/67108864:ℚ) (2706928934654,2706928934681) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (46072731/67108864:ℚ) (5509582293051,5509582293076) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (29295515/67108864:ℚ) (2688110887720,2688110887747) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw292,pw293,pw294,pw292]⟩

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_leaf box_10101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt75 pt16 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def pw295 := cornerPower qLo qHi (2074481/4194304:ℚ) (3276400723186,3276400723213) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (3168399/4194304:ℚ) (6410911909702,6410911909724) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1595535/4194304:ℚ) (2161256603764,2161256603790) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1550193/4194304:ℚ) (2064722587875,2064722587900) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw295,pw296,pw297,pw298]⟩

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_leaf box_10101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt73 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def pw299 := cornerPower qLo qHi (2002937/4194304:ℚ) (3099122490308,3099122490336) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2715655/4194304:ℚ) (5020909169961,5020909169987) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1929223/4194304:ℚ) (2920302577907,2920302577934) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1740793/4194304:ℚ) (2481318858759,2481318858786) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw299,pw300,pw301,pw302]⟩

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_leaf box_101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt76 pt19 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw303 := cornerPower qLo qHi (60327029/134217728:ℚ) (2815436781835,2815436781862) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (82279307/134217728:ℚ) (4604314130163,4604314130190) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (65502091/134217728:ℚ) (3207727398519,3207727398547) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw303,pw304,pw305,pw303]⟩

private def pw306 := cornerPower qLo qHi (1967165/4194304:ℚ) (3011854806861,3011854806889) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (2489283/4194304:ℚ) (4373914315728,4373914315755) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2096067/4194304:ℚ) (3330600382371,3330600382399) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (1836093/4194304:ℚ) (2700042276834,2700042276860) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw306,pw307,pw308,pw309]⟩

private theorem check_10101010100 : CornerCheck form profiles criticalQ box_10101010100 :=
  cornerCheck_leaf box_10101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt79 pt23 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def box_1010101010100 : RayRectangle := box_101010101010.half false false

private def pw310 := cornerPower qLo qHi (122131605/268435456:ℚ) (2870278908923,2870278908950) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (154692459/268435456:ℚ) (4174518215599,4174518215627) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (137915243/268435456:ℚ) (3480046801225,3480046801252) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw310,pw311,pw312,pw310]⟩

private def pw313 := cornerPower qLo qHi (1949279/4194304:ℚ) (2968566805590,2968566805618) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (2376097/4194304:ℚ) (4062917548070,4062917548098) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (2179489/4194304:ℚ) (3543128330261,3543128330289) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (1883743/4194304:ℚ) (2811942300675,2811942300702) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw97,pw80,![pw313,pw314,pw315,pw316]⟩

private theorem check_1010101010100 : CornerCheck form profiles criticalQ box_1010101010100 :=
  cornerCheck_leaf box_1010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt81 pt27 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1010101010101 : RayRectangle := box_101010101010.half false true

private def pw317 := cornerPower qLo qHi (127376107/268435456:ℚ) (3068070730887,3068070730915) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (149447957/268435456:ℚ) (3952436967102,3952436967130) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (141059349/268435456:ℚ) (3606627114400,3606627114428) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (118987499/268435456:ℚ) (2754048982652,2754048982679) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw80,![pw317,pw318,pw319,pw320]⟩

private theorem check_1010101010101 : CornerCheck form profiles criticalQ box_1010101010101 :=
  cornerCheck_leaf box_1010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt82 pt28 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_101010101010 : CornerCheck form profiles criticalQ box_101010101010 :=
  cornerCheck_split box_101010101010 false check_1010101010100 check_1010101010101

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def pw321 := cornerPower qLo qHi (65571531/134217728:ℚ) (3213118848894,3213118848922) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (77034805/134217728:ℚ) (4147909313731,4147909313758) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (68646197/134217728:ℚ) (3455169676575,3455169676603) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (57182923/134217728:ℚ) (2586439936297,2586439936324) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw15,pw62,![pw321,pw322,pw323,pw324]⟩

private theorem check_101010101011 : CornerCheck form profiles criticalQ box_101010101011 :=
  cornerCheck_leaf box_101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10101010101 : CornerCheck form profiles criticalQ box_10101010101 :=
  cornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw325 := cornerPower qLo qHi (66716235/134217728:ℚ) (3302476182825,3302476182853) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (84278709/134217728:ℚ) (4782904888906,4782904888933) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (63307189/134217728:ℚ) (3039041470935,3039041470962) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (54133323/134217728:ℚ) (2371251685335,2371251685361) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw80,pw41,![pw325,pw326,pw327,pw328]⟩

private theorem check_10101010110 : CornerCheck form profiles criticalQ box_10101010110 :=
  cornerCheck_leaf box_10101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt78 pt80 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half true false

private def pw329 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (129665515/268435456:ℚ) (3155930701417,3155930701445) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (163935765/268435456:ℚ) (4576723298506,4576723298533) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (130381333/268435456:ℚ) (3183588951958,3183588951985) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (112888299/268435456:ℚ) (2533678184144,2533678184170) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw80,pw329,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (134910017/268435456:ℚ) (3360624965172,3360624965200) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (158691263/268435456:ℚ) (4346842297816,4346842297844) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (133525439/268435456:ℚ) (3306123922237,3306123922265) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (109744193/268435456:ℚ) (2422747281593,2422747281619) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw329,![pw334,pw335,pw336,pw337]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw81.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw81 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101010101110 : CornerCheck form profiles criticalQ box_101010101110 :=
  cornerCheck_leaf box_101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_101010101111 : RayRectangle := box_10101010111.half true true

private def pw338 := cornerPower qLo qHi (34669243/67108864:ℚ) (3510560353268,3510560353295) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (40828229/67108864:ℚ) (4549193718824,4549193718852) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (32439621/67108864:ℚ) (3159517864950,3159517864978) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (26280635/67108864:ℚ) (2263038673552,2263038673578) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw342.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw342 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101010101111 : CornerCheck form profiles criticalQ box_101010101111 :=
  cornerCheck_leaf box_101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt85 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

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

private def pw343 := cornerPower qLo qHi (35813947/67108864:ℚ) (3696041351656,3696041351684) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (48072133/67108864:ℚ) (5893324283228,5893324283252) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (27100613/67108864:ℚ) (2375967754822,2375967754848) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (23231035/67108864:ℚ) (1861186189277,1861186189301) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw343,pw344,pw345,pw346]⟩

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_leaf box_101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt77 pt78 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_101010111 : RayRectangle := box_10101011.half false true

private def box_1010101110 : RayRectangle := box_101010111.half true false

private def box_10101011100 : RayRectangle := box_1010101110.half false false

private def pw347 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (67860939/134217728:ℚ) (3392734914177,3392734914205) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (91522613/134217728:ℚ) (5450672672063,5450672672089) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (57968181/134217728:ℚ) (2642960301285,2642960301312) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (51083723/134217728:ℚ) (2163041717124,2163041717149) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw62,pw347,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (35241595/67108864:ℚ) (3602860312458,3602860312486) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (44450181/67108864:ℚ) (5205232569504,5205232569530) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (29770117/67108864:ℚ) (2757460335957,2757460335984) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (24755835/67108864:ℚ) (2058491523954,2058491523978) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw80,pw347,![pw352,pw353,pw354,pw355]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw63.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101011100 : CornerCheck form profiles criticalQ box_10101011100 :=
  cornerCheck_leaf box_10101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt90 pt85 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_10101011101 : RayRectangle := box_1010101110.half false true

private def pw356 := cornerPower qLo qHi (73105441/134217728:ℚ) (3817609534667,3817609534695) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (86278111/134217728:ℚ) (4963991478924,4963991478951) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (61112287/134217728:ℚ) (2873742685395,2873742685422) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (47939617/134217728:ℚ) (1955865471152,1955865471177) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw15,pw347,![pw356,pw357,pw358,pw359]⟩

private theorem check_10101011101 : CornerCheck form profiles criticalQ box_10101011101 :=
  cornerCheck_leaf box_10101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt91 pt88 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1010101110 : CornerCheck form profiles criticalQ box_1010101110 :=
  cornerCheck_split box_1010101110 false check_10101011100 check_10101011101

private def box_1010101111 : RayRectangle := box_101010111.half true true

private def pw360 := cornerPower qLo qHi (19218099/33554432:ℚ) (4134057603705,4134057603733) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (22724941/33554432:ℚ) (5391997100095,5391997100120) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (14336333/33554432:ℚ) (2598092610525,2598092610552) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (10829491/33554432:ℚ) (1665553510419,1665553510442) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw364.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw364 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101111 : CornerCheck form profiles criticalQ box_1010101111 :=
  cornerCheck_leaf box_1010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt89 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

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

private def pw365 := cornerPower qLo qHi (20362803/33554432:ℚ) (4531083734188,4531083734215) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (29968845/33554432:ℚ) (8360075913696,8360075913709) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (8997325/33554432:ℚ) (1241588295709,1241588295730) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (7779891/33554432:ℚ) (986059774689,986059774707) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw365,pw366,pw367,pw368]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt77 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half true false

private def box_101011100 : RayRectangle := box_10101110.half false false

private def pw369 := cornerPower qLo qHi (36958651/67108864:ℚ) (3885023313573,3885023313601) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (55316037/67108864:ℚ) (7361663356499,7361663356517) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (21761605/67108864:ℚ) (1678078728282,1678078728305) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (20181435/67108864:ℚ) (1489095104239,1489095104261) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw41,pw200,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (19790451/33554432:ℚ) (4330891373458,4330891373485) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (26346893/33554432:ℚ) (6816265075033,6816265075054) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (11666829/33554432:ℚ) (1874234232281,1874234232305) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (9304691/33554432:ℚ) (1309483135703,1309483135724) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw62,pw200,![pw373,pw374,pw375,pw376]⟩

private theorem check_101011100 : CornerCheck form profiles criticalQ box_101011100 :=
  cornerCheck_leaf box_101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt95 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_101011101 : RayRectangle := box_10101110.half false true

private def box_1010111010 : RayRectangle := box_101011101.half false false

private def pw377 := cornerPower qLo qHi (74250145/134217728:ℚ) (3912787003378,3912787003406) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (93522015/134217728:ℚ) (5640604894680,5640604894705) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (55773279/134217728:ℚ) (2486114516749,2486114516775) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (44890017/134217728:ℚ) (1762367834249,1762367834272) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw80,pw13,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (81784055/134217728:ℚ) (4560465738733,4560465738760) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (102765321/134217728:ℚ) (6549415124633,6549415124655) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (48239369/134217728:ℚ) (1975284089561,1975284089586) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (35646711/134217728:ℚ) (1222907981736,1222907981756) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw80,pw200,![pw381,pw382,pw383,pw384]⟩

private theorem check_1010111010 : CornerCheck form profiles criticalQ box_1010111010 :=
  cornerCheck_leaf box_1010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1010111011 : RayRectangle := box_101011101.half false true

private def pw385 := cornerPower qLo qHi (42203153/67108864:ℚ) (4794387100718,4794387100745) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (50071535/67108864:ℚ) (6286519010957,6286519010980) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (24905711/67108864:ℚ) (2078278994707,2078278994732) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (17037329/67108864:ℚ) (1138538178118,1138538178138) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw15,pw200,![pw385,pw386,pw387,pw388]⟩

private theorem check_1010111011 : CornerCheck form profiles criticalQ box_1010111011 :=
  cornerCheck_leaf box_1010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt98 pt93 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_101011101 : CornerCheck form profiles criticalQ box_101011101 :=
  cornerCheck_split box_101011101 false check_1010111010 check_1010111011

private theorem check_10101110 : CornerCheck form profiles criticalQ box_10101110 :=
  cornerCheck_split box_10101110 false check_101011100 check_101011101

private def box_10101111 : RayRectangle := box_1010111.half true true

private def box_101011110 : RayRectangle := box_10101111.half false false

private def pw389 := cornerPower qLo qHi (43347857/67108864:ℚ) (5002126761770,5002126761796) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (57315439/67108864:ℚ) (7787839103564,7787839103580) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (19566703/67108864:ℚ) (1417847202319,1417847202340) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (13987729/67108864:ℚ) (832892102673,832892102690) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw62,pw3,![pw389,pw390,pw391,pw392]⟩

private theorem check_101011110 : CornerCheck form profiles criticalQ box_101011110 :=
  cornerCheck_leaf box_101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt94 pt96 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_101011111 : RayRectangle := box_10101111.half false true

private def box_1010111110 : RayRectangle := box_101011111.half false false

private def pw393 := cornerPower qLo qHi (89317965/134217728:ℚ) (5244040018533,5244040018559) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (112008627/134217728:ℚ) (7507370807045,7507370807063) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (40705459/134217728:ℚ) (1509177168100,1509177168123) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (26403405/134217728:ℚ) (759939145896,759939145912) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw80,pw3,![pw393,pw394,pw395,pw396]⟩

private theorem check_1010111110 : CornerCheck form profiles criticalQ box_1010111110 :=
  cornerCheck_leaf box_1010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt100 pt98 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1010111111 : RayRectangle := box_101011111.half false true

private def pw397 := cornerPower qLo qHi (11492527/16777216:ℚ) (5490144126287,5490144126312) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (13673297/16777216:ℚ) (7230717489144,7230717489163) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (5284689/16777216:ℚ) (1602594256733,1602594256755) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (3103919/16777216:ℚ) (689484323188,689484323203) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw397,pw398,pw399,pw400]⟩

private theorem check_1010111111 : CornerCheck form profiles criticalQ box_1010111111 :=
  cornerCheck_leaf box_1010111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt101 pt99 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_101011111 : CornerCheck form profiles criticalQ box_101011111 :=
  cornerCheck_split box_101011111 false check_1010111110 check_1010111111

private theorem check_10101111 : CornerCheck form profiles criticalQ box_10101111 :=
  cornerCheck_split box_10101111 false check_101011110 check_101011111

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

private def pw401 := cornerPower qLo qHi (12637231/16777216:ℚ) (6381780750784,6381780750806) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (20917201/16777216:ℚ) (14184483651965,14184483652001) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (54319/16777216:ℚ) (1131907345,1131907348) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw401,pw402,pw403,pw403]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt71 pt74 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw404 := cornerPower qLo qHi (21507507/33554432:ℚ) (4941387710130,4941387710156) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (37212749/33554432:ℚ) (11782329558791,11782329558807) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (3658317/33554432:ℚ) (298210842691,298210842701) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (4730291/33554432:ℚ) (448141934461,448141934474) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw13,pw222,![pw404,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (12064879/16777216:ℚ) (5929775388977,5929775389001) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (17295249/16777216:ℚ) (10493792628753,10493792628759) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (2615185/16777216:ℚ) (525521592964,525521592977) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (1579119/16777216:ℚ) (236235413467,236235413476) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw41,pw222,![pw408,pw409,pw410,pw411]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt104 pt94 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw412 := cornerPower qLo qHi (50881767/67108864:ℚ) (6448511071545,6448511071567) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (66558745/67108864:ℚ) (9870385958696,9870385958700) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (12032793/67108864:ℚ) (656088891989,656088892004) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (4744423/67108864:ℚ) (150088604064,150088604071) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw62,pw222,![pw412,pw413,pw414,pw415]⟩

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt105 pt100 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def pw416 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (11778703/16777216:ℚ) (5708397634498,5708397634523) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (15484273/16777216:ℚ) (8806375916488,8806375916498) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (3949937/16777216:ℚ) (1010271117027,1010271117045) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (2341519/16777216:ℚ) (441067306738,441067306750) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw62,pw416,![pw417,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (49737063/67108864:ℚ) (6220091501450,6220091501473) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (59314841/67108864:ℚ) (8222801976741,8222801976755) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (17371801/67108864:ℚ) (1174167266166,1174167266186) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (7794023/67108864:ℚ) (329633399109,329633399119) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw15,pw416,![pw421,pw422,pw423,pw424]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt107 pt102 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw425 := cornerPower qLo qHi (26752009/33554432:ℚ) (6983128092788,6983128092808) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (31968247/33554432:ℚ) (9261184654620,9261184654627) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (6802423/33554432:ℚ) (797047626239,797047626256) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1586185/33554432:ℚ) (79304340411,79304340416) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw15,pw222,![pw425,pw426,pw427,pw428]⟩

private def pw429 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw429.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw429 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt106 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw430 := cornerPower qLo qHi (27896713/33554432:ℚ) (7462614175507,7462614175525) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (39212151/33554432:ℚ) (12801346129121,12801346129145) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1463415/33554432:ℚ) (69798313032,69798313038) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw430,pw431,pw432,pw432]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt103 pt105 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw433 := cornerPower qLo qHi (7629741/8388608:ℚ) (8604607769185,8604607769197) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (9147475/8388608:ℚ) (11471297662458,11471297662472) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (758867/8388608:ℚ) (221846827523,221846827531) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw433,pw434,pw435,pw435]⟩

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_leaf box_1011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt110 pt109 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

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

private def pw436 := cornerPower qLo qHi (64999179/134217728:ℚ) (3168780230456,3168780230483) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (73412853/134217728:ℚ) (3843084588664,3843084588692) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (71315701/134217728:ℚ) (3670541217270,3670541217298) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (58707723/134217728:ℚ) (2696601376378,2696601376405) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw97,pw80,![pw436,pw437,pw438,pw439]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt83 pt40 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pw440 := cornerPower qLo qHi (132620609/268435456:ℚ) (3270685150177,3270685150204) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (144203455/268435456:ℚ) (3734868732798,3734868732826) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (115843393/268435456:ℚ) (2639601949084,2639601949111) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw440,pw441,pw441,pw442]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt112 pt41 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw443 := cornerPower qLo qHi (133765313/268435456:ℚ) (3315542500662,3315542500689) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (151447359/268435456:ℚ) (4036573969879,4036573969906) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (138864447/268435456:ℚ) (3518085346288,3518085346316) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (112793793/268435456:ℚ) (2530317137559,2530317137586) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw97,pw62,![pw443,pw444,pw445,pw446]⟩

private theorem check_1100000000010 : CornerCheck form profiles criticalQ box_1100000000010 :=
  cornerCheck_leaf box_1100000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt112 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pw447 := cornerPower qLo qHi (34096891/67108864:ℚ) (3419147482571,3419147482599) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (37206277/67108864:ℚ) (3926360622305,3926360622333) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (35109125/67108864:ℚ) (3581419046859,3581419046887) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (27805435/67108864:ℚ) (2474650050406,2474650050432) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw447,pw448,pw449,pw450]⟩

private theorem check_1100000000011 : CornerCheck form profiles criticalQ box_1100000000011 :=
  cornerCheck_leaf box_1100000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt114 pt113 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pw451 := cornerPower qLo qHi (137865111/268435456:ℚ) (3478042049200,3478042049228) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (138958953/268435456:ℚ) (3521880943384,3521880943412) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (147347561/268435456:ℚ) (3864756524267,3864756524295) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (112699287/268435456:ℚ) (2526957737887,2526957737913) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw62,pw80,![pw451,pw452,pw453,pw454]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt113 pt43 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw455 := cornerPower qLo qHi (70816033/134217728:ℚ) (3629863767105,3629863767133) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (71790303/134217728:ℚ) (3709332776783,3709332776811) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (54038817/134217728:ℚ) (2364693714641,2364693714667) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw455,pw456,pw456,pw457]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half true false

private def box_1100000001000 : RayRectangle := box_110000000100.half false false

private def pw458 := cornerPower qLo qHi (34383067/67108864:ℚ) (3464742650845,3464742650873) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (39017253/67108864:ℚ) (4233548737979,4233548738006) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (33774373/67108864:ℚ) (3368029787650,3368029787678) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (27043035/67108864:ℚ) (2367971862109,2367971862135) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw97,pw329,![pw458,pw459,pw460,pw461]⟩

private theorem check_1100000001000 : CornerCheck form profiles criticalQ box_1100000001000 :=
  cornerCheck_leaf box_1100000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt87 pt114 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1100000001001 : RayRectangle := box_110000000100.half false true

private def pw462 := cornerPower qLo qHi (140154519/268435456:ℚ) (3570028127285,3570028127313) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (153446761/268435456:ℚ) (4121363262284,4121363262311) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (136669545/268435456:ℚ) (3430358482889,3430358482917) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (106600087/268435456:ℚ) (2313660136723,2313660136749) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw80,pw329,![pw462,pw463,pw464,pw465]⟩

private theorem check_1100000001001 : CornerCheck form profiles criticalQ box_1100000001001 :=
  cornerCheck_leaf box_1100000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_110000000100 : CornerCheck form profiles criticalQ box_110000000100 :=
  cornerCheck_split box_110000000100 false check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half true true

private def box_1100000001010 : RayRectangle := box_110000000101.half false false

private def pw466 := cornerPower qLo qHi (141299223/268435456:ℚ) (3616352737548,3616352737576) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (160690665/268435456:ℚ) (4433965669875,4433965669902) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (131330537/268435456:ℚ) (3220402100870,3220402100898) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (103550487/268435456:ℚ) (2209634572687,2209634572712) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw97,pw41,![pw466,pw467,pw468,pw469]⟩

private theorem check_1100000001010 : CornerCheck form profiles criticalQ box_1100000001010 :=
  cornerCheck_leaf box_1100000001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt118 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1100000001011 : RayRectangle := box_110000000101.half false true

private def pw470 := cornerPower qLo qHi (71960737/134217728:ℚ) (3723299888114,3723299888142) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (79034207/134217728:ℚ) (4319832364054,4319832364082) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (66451295/134217728:ℚ) (3281714158769,3281714158797) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (50989217/134217728:ℚ) (2156702646235,2156702646260) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw80,pw41,![pw470,pw471,pw472,pw473]⟩

private theorem check_1100000001011 : CornerCheck form profiles criticalQ box_1100000001011 :=
  cornerCheck_leaf box_1100000001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt120 pt119 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110000000101 : CornerCheck form profiles criticalQ box_110000000101 :=
  cornerCheck_split box_110000000101 false check_1100000001010 check_1100000001011

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_split box_11000000010 true check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def box_110000000110 : RayRectangle := box_11000000011.half true false

private def pw474 := cornerPower qLo qHi (145399021/268435456:ℚ) (3784066214576,3784066214604) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (148202259/268435456:ℚ) (3900348037859,3900348037887) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (139813651/268435456:ℚ) (3556276293596,3556276293623) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (103455981/268435456:ℚ) (2206439132258,2206439132283) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw62,pw329,![pw474,pw475,pw476,pw477]⟩

private theorem check_110000000110 : CornerCheck form profiles criticalQ box_110000000110 :=
  cornerCheck_leaf box_110000000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt119 pt117 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_110000000111 : RayRectangle := box_11000000011.half true true

private def pw478 := cornerPower qLo qHi (18645747/33554432:ℚ) (3940623591566,3940623591593) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (19102989/33554432:ℚ) (4094880167015,4094880167042) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (17005837/33554432:ℚ) (3405613344707,3405613344735) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (12354291/33554432:ℚ) (2052267413473,2052267413498) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw478,pw479,pw480,pw481]⟩

private theorem check_110000000111 : CornerCheck form profiles criticalQ box_110000000111 :=
  cornerCheck_leaf box_110000000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_split box_11000000011 true check_110000000110 check_110000000111

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def pw482 := cornerPower qLo qHi (148354115/268435456:ℚ) (3906684248444,3906684248472) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (128469949/268435456:ℚ) (3109934578013,3109934578040) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (153635773/268435456:ℚ) (4129412373866,4129412373894) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (106411075/268435456:ℚ) (2307161458460,2307161458485) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw41,pw80,![pw482,pw483,pw484,pw485]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt116 pt45 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private def pw486 := cornerPower qLo qHi (76060535/134217728:ℚ) (4065071563325,4065071563352) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (66545801/134217728:ℚ) (3289114576796,3289114576824) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (74934409/134217728:ℚ) (3970092875544,3970092875572) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (50894711/134217728:ℚ) (2150370444439,2150370444465) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw41,pw62,![pw486,pw487,pw488,pw489]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw490 := cornerPower qLo qHi (39913745/67108864:ℚ) (4388756330534,4388756330561) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (35583727/67108864:ℚ) (3658455132101,3658455132129) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (23136529/67108864:ℚ) (1849199967888,1849199967912) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw490,pw491,pw491,pw492]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt123 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def pw493 := cornerPower qLo qHi (18931923/33554432:ℚ) (4036912987267,4036912987295) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (20913965/33554432:ℚ) (4727001915399,4727001915426) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (15671085/33554432:ℚ) (2991788172640,2991788172667) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (11591891/33554432:ℚ) (1855189505890,1855189505914) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw80,pw347,![pw493,pw494,pw495,pw496]⟩

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_leaf box_11000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt92 pt121 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw497 := cornerPower qLo qHi (78349943/134217728:ℚ) (4260704523878,4260704523905) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (81033609/134217728:ℚ) (4494318703302,4494318703329) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (64256393/134217728:ℚ) (3111578306537,3111578306565) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (44795511/134217728:ℚ) (1756490808654,1756490808678) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw62,pw347,![pw497,pw498,pw499,pw500]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt127 pt123 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def box_11000001010 : RayRectangle := box_1100000101.half false false

private def pw501 := cornerPower qLo qHi (79494647/134217728:ℚ) (4359788420793,4359788420821) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (88277513/134217728:ℚ) (5147549727351,5147549727377) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (58917385/134217728:ℚ) (2711881026374,2711881026401) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (41745911/134217728:ℚ) (1570773097406,1570773097429) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw80,pw13,![pw501,pw502,pw503,pw504]⟩

private theorem check_11000001010 : CornerCheck form profiles criticalQ box_11000001010 :=
  cornerCheck_leaf box_11000001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt93 pt127 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11000001011 : RayRectangle := box_1100000101.half false true

private def pw505 := cornerPower qLo qHi (41058449/67108864:ℚ) (4589917775539,4589917775566) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (42827631/67108864:ℚ) (4907313639941,4907313639967) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (30244719/67108864:ℚ) (2827459554318,2827459554345) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (20086929/67108864:ℚ) (1478058050788,1478058050810) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw505,pw506,pw507,pw508]⟩

private theorem check_11000001011 : CornerCheck form profiles criticalQ box_11000001011 :=
  cornerCheck_leaf box_11000001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt129 pt128 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_split box_1100000101 false check_11000001010 check_11000001011

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private def pw509 := cornerPower qLo qHi (83594445/134217728:ℚ) (4721502841122,4721502841149) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (75789107/134217728:ℚ) (4042103271089,4042103271117) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (67400499/134217728:ℚ) (3356321737058,3356321737085) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (41651405/134217728:ℚ) (1565140740849,1565140740872) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw41,pw347,![pw509,pw510,pw511,pw512]⟩

private theorem check_1100000110 : CornerCheck form profiles criticalQ box_1100000110 :=
  cornerCheck_leaf box_1100000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt128 pt126 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1100000111 : RayRectangle := box_110000011.half true true

private def pw513 := cornerPower qLo qHi (10920175/16777216:ℚ) (5063139243657,5063139243683) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (10051345/16777216:ℚ) (4439689864691,4439689864718) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (7954193/16777216:ℚ) (3063909806360,3063909806387) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (4628719/16777216:ℚ) (1298958663543,1298958663564) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw513,pw514,pw515,pw516]⟩

private theorem check_1100000111 : CornerCheck form profiles criticalQ box_1100000111 :=
  cornerCheck_leaf box_1100000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_split box_110000011 true check_1100000110 check_1100000111

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw517 := cornerPower qLo qHi (38769041/67108864:ℚ) (4190941821598,4190941821625) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (28339823/67108864:ℚ) (2550453291362,2550453291389) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (40922735/67108864:ℚ) (4565894857866,4565894857893) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (26186129/67108864:ℚ) (2250153886429,2250153886454) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw347,pw15,![pw517,pw518,pw519,pw520]⟩

private def pw521 := cornerPower qLo qHi (81305037/134217728:ℚ) (4518202171395,4518202171422) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (61301299/134217728:ℚ) (2887842721699,2887842721726) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (78078515/134217728:ℚ) (4237333599513,4237333599540) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (47750605/134217728:ℚ) (1943657277459,1943657277484) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw347,pw62,![pw521,pw522,pw523,pw524]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt125 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw525 := cornerPower qLo qHi (86549539/134217728:ℚ) (4988765887192,4988765887218) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (56056797/134217728:ℚ) (2506174906022,2506174906048) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (81222621/134217728:ℚ) (4510945291482,4510945291509) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (44606499/134217728:ℚ) (1744758509052,1744758509075) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw13,pw62,![pw525,pw526,pw527,pw528]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt134 pt48 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half true true

private def box_1100001010 : RayRectangle := box_110000101.half false false

private def pw529 := cornerPower qLo qHi (10633999/16777216:ℚ) (4854455514873,4854455514899) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (8240369/16777216:ℚ) (3240455033127,3240455033155) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (9288945/16777216:ℚ) (3917917830591,3917917830619) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (5391119/16777216:ℚ) (1654049639864,1654049639887) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw347,pw41,![pw529,pw530,pw531,pw532]⟩

private theorem check_1100001010 : CornerCheck form profiles criticalQ box_1100001010 :=
  cornerCheck_leaf box_1100001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt126 pt134 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1100001011 : RayRectangle := box_110000101.half false true

private def pw533 := cornerPower qLo qHi (45158247/67108864:ℚ) (5337262875042,5337262875068) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (30339225/67108864:ℚ) (2841475479754,2841475479781) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (38727833/67108864:ℚ) (4183883652689,4183883652717) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (19992423/67108864:ℚ) (1467051331404,1467051331426) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw533,pw534,pw535,pw536]⟩

private theorem check_1100001011 : CornerCheck form profiles criticalQ box_1100001011 :=
  cornerCheck_leaf box_1100001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt136 pt135 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_split box_110000101 false check_1100001010 check_1100001011

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def box_110000110 : RayRectangle := box_11000011.half false false

private def box_1100001100 : RayRectangle := box_110000110.half true false

private def pw537 := cornerPower qLo qHi (88838947/134217728:ℚ) (5199534309150,5199534309175) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (70544605/134217728:ℚ) (3607837293352,3607837293380) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (38507299/134217728:ℚ) (1382061648812,1382061648833) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw347,pw347,![pw537,pw538,pw538,pw539]⟩

private theorem check_1100001100 : CornerCheck form profiles criticalQ box_1100001100 :=
  cornerCheck_leaf box_1100001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt131 pt136 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1100001101 : RayRectangle := box_110000110.half true true

private def pw540 := cornerPower qLo qHi (46302951/67108864:ℚ) (5553281200334,5553281200359) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (37583129/67108864:ℚ) (3989579484300,3989579484328) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33388825/67108864:ℚ) (3307295866231,3307295866259) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (16942823/67108864:ℚ) (1128544652025,1128544652044) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw347,pw13,![pw540,pw541,pw542,pw543]⟩

private theorem check_1100001101 : CornerCheck form profiles criticalQ box_1100001101 :=
  cornerCheck_leaf box_1100001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110000110 : CornerCheck form profiles criticalQ box_110000110 :=
  cornerCheck_split box_110000110 true check_1100001100 check_1100001101

private def box_110000111 : RayRectangle := box_11000011.half false true

private def pw544 := cornerPower qLo qHi (24462601/33554432:ℚ) (6059938822793,6059938822817) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (17480439/33554432:ℚ) (3557480210145,3557480210173) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (7685385/33554432:ℚ) (967142449288,967142449307) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw544,pw545,pw545,pw546]⟩

private theorem check_110000111 : CornerCheck form profiles criticalQ box_110000111 :=
  cornerCheck_leaf box_110000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt139 pt137 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_split box_11000011 false check_110000110 check_110000111

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def box_110001000 : RayRectangle := box_11000100.half false false

private def box_1100010000 : RayRectangle := box_110001000.half false false

private def box_11000100000 : RayRectangle := box_1100010000.half true false

private def box_110001000000 : RayRectangle := box_11000100000.half false false

private def pw547 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (80639351/134217728:ℚ) (4459710478748,4459710478775) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (95521417/134217728:ℚ) (5832927431252,5832927431276) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (53578377/134217728:ℚ) (2332838820783,2332838820809) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (38696311/134217728:ℚ) (1392829160387,1392829160409) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw15,pw547,![pw548,pw549,pw550,pw551]⟩

private def pw552 := cornerPower qLo qHi (156367043/268435456:ℚ) (4246369408726,4246369408754) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (179177277/268435456:ℚ) (5269250231411,5269250231437) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (116262717/268435456:ℚ) (2654761809444,2654761809470) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (85063875/268435456:ℚ) (1617907137660,1617907137683) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw97,pw13,![pw552,pw553,pw554,pw555]⟩

private def pw556 := cornerPower qLo qHi (163900953/268435456:ℚ) (4575183010491,4575183010518) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (188420583/268435456:ℚ) (5706541507415,5706541507439) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (108728807/268435456:ℚ) (2387315061315,2387315061341) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (75820569/268435456:ℚ) (1348254376782,1348254376803) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw97,pw547,![pw556,pw557,pw558,pw559]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw42.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110001000000 : CornerCheck form profiles criticalQ box_110001000000 :=
  cornerCheck_leaf box_110001000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_110001000001 : RayRectangle := box_11000100000.half false true

private def pw560 := cornerPower qLo qHi (41630801/67108864:ℚ) (4691741333870,4691741333896) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (46449583/67108864:ℚ) (5581180328908,5581180328933) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (27575215/67108864:ℚ) (2442254009115,2442254009142) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (18562129/67108864:ℚ) (1304216981571,1304216981592) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw80,pw547,![pw560,pw561,pw562,pw563]⟩

private theorem check_110001000001 : CornerCheck form profiles criticalQ box_110001000001 :=
  cornerCheck_leaf box_110001000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt143 pt129 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_11000100000 : CornerCheck form profiles criticalQ box_11000100000 :=
  cornerCheck_split box_11000100000 false check_110001000000 check_110001000001

private def box_11000100001 : RayRectangle := box_1100010000.half true true

private def box_110001000010 : RayRectangle := box_11000100001.half false false

private def pw564 := cornerPower qLo qHi (171434863/268435456:ℚ) (4912960126643,4912960126669) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (197663889/268435456:ℚ) (6156566909786,6156566909809) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (101194897/268435456:ℚ) (2130497756936,2130497756961) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (66577263/268435456:ℚ) (1097193205105,1097193205124) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw97,pw200,![pw564,pw565,pw566,pw567]⟩

private def pw568 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw568.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw568 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110001000010 : CornerCheck form profiles criticalQ box_110001000010 :=
  cornerCheck_leaf box_110001000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt99 pt143 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_110001000011 : RayRectangle := box_11000100001.half false true

private def pw569 := cornerPower qLo qHi (87028557/134217728:ℚ) (5032598878320,5032598878346) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (97520819/134217728:ℚ) (6027619385568,6027619385591) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (51383475/134217728:ℚ) (2183193224893,2183193224919) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (32502605/134217728:ℚ) (1056415416745,1056415416764) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw80,pw200,![pw569,pw570,pw571,pw572]⟩

private theorem check_110001000011 : CornerCheck form profiles criticalQ box_110001000011 :=
  cornerCheck_leaf box_110001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt145 pt144 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11000100001 : CornerCheck form profiles criticalQ box_11000100001 :=
  cornerCheck_split box_11000100001 false check_110001000010 check_110001000011

private theorem check_1100010000 : CornerCheck form profiles criticalQ box_1100010000 :=
  cornerCheck_split box_1100010000 true check_11000100000 check_11000100001

private def box_1100010001 : RayRectangle := box_110001000.half false true

private def box_11000100010 : RayRectangle := box_1100010001.half true false

private def pw573 := cornerPower qLo qHi (85883853/134217728:ℚ) (4928086993858,4928086993884) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (90276915/134217728:ℚ) (5333556241425,5333556241451) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (56722483/134217728:ℚ) (2553509086708,2553509086734) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (35552205/134217728:ℚ) (1217773274671,1217773274691) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw62,pw547,![pw573,pw574,pw575,pw576]⟩

private theorem check_11000100010 : CornerCheck form profiles criticalQ box_11000100010 :=
  cornerCheck_leaf box_11000100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt144 pt130 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11000100011 : RayRectangle := box_1100010001.half true true

private def pw577 := cornerPower qLo qHi (11206351/16777216:ℚ) (5275046925506,5275046925531) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (11862321/16777216:ℚ) (5772760510805,5772760510829) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (6619441/16777216:ℚ) (2290002181524,2290002181550) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (3866319/16777216:ℚ) (976584206376,976584206394) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw62,pw200,![pw577,pw578,pw579,pw580]⟩

private theorem check_11000100011 : CornerCheck form profiles criticalQ box_11000100011 :=
  cornerCheck_leaf box_11000100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1100010001 : CornerCheck form profiles criticalQ box_1100010001 :=
  cornerCheck_split box_1100010001 true check_11000100010 check_11000100011

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_split box_110001000 false check_1100010000 check_1100010001

private def box_110001001 : RayRectangle := box_11000100.half false true

private def box_1100010010 : RayRectangle := box_110001001.half true false

private def pw581 := cornerPower qLo qHi (91128355/134217728:ℚ) (5413504317103,5413504317128) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (85032413/134217728:ℚ) (4850876375353,4850876375380) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (59866589/134217728:ℚ) (2781454363923,2781454363950) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (32408099/134217728:ℚ) (1051551061431,1051551061450) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw41,pw547,![pw581,pw582,pw583,pw584]⟩

private theorem check_1100010010 : CornerCheck form profiles criticalQ box_1100010010 :=
  cornerCheck_leaf box_1100010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt147 pt132 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1100010011 : RayRectangle := box_110001001.half true true

private def pw585 := cornerPower qLo qHi (47447655/67108864:ℚ) (5772446395142,5772446395166) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (44827033/67108864:ℚ) (5275350766806,5275350766832) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (28049817/67108864:ℚ) (2509211020788,2509211020815) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (13893223/67108864:ℚ) (823990667336,823990667353) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw41,pw200,![pw585,pw586,pw587,pw588]⟩

private theorem check_1100010011 : CornerCheck form profiles criticalQ box_1100010011 :=
  cornerCheck_leaf box_1100010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt148 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_split box_110001001 true check_1100010010 check_1100010011

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def box_110001010 : RayRectangle := box_11000101.half false false

private def box_1100010100 : RayRectangle := box_110001010.half false false

private def box_11000101000 : RayRectangle := box_1100010100.half true false

private def pw589 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (88173261/134217728:ℚ) (5137918008681,5137918008707) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (104764723/134217728:ℚ) (6752525839060,6752525839080) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (46044467/134217728:ℚ) (1834742061391,1834742061415) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (29453005/134217728:ℚ) (903683742371,903683742389) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw15,pw589,![pw590,pw591,pw592,pw593]⟩

private def pw594 := cornerPower qLo qHi (11349439/16777216:ℚ) (5382198939527,5382198939552) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (12767809/16777216:ℚ) (6486611241756,6486611241777) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (5952065/16777216:ℚ) (1935013908965,1935013908989) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (3485119/16777216:ℚ) (828436972549,828436972566) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw80,pw589,![pw594,pw595,pw596,pw597]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw213.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw213 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000101000 : CornerCheck form profiles criticalQ box_11000101000 :=
  cornerCheck_leaf box_11000101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt151 pt146 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11000101001 : RayRectangle := box_1100010100.half true true

private def pw598 := cornerPower qLo qHi (94562467/134217728:ℚ) (5740389046268,5740389046292) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (106764125/134217728:ℚ) (6957916848938,6957916848958) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (43849565/134217728:ℚ) (1698065889726,1698065889749) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (23259299/134217728:ℚ) (621592156554,621592156569) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw80,pw3,![pw598,pw599,pw600,pw601]⟩

private def pw602 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw602.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw602 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000101001 : CornerCheck form profiles criticalQ box_11000101001 :=
  cornerCheck_leaf box_11000101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt102 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1100010100 : CornerCheck form profiles criticalQ box_1100010100 :=
  cornerCheck_split box_1100010100 true check_11000101000 check_11000101001

private def box_1100010101 : RayRectangle := box_110001010.half false true

private def box_11000101010 : RayRectangle := box_1100010101.half true false

private def pw603 := cornerPower qLo qHi (93417763/134217728:ℚ) (5630642274582,5630642274606) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (99520221/134217728:ℚ) (6224660471438,6224660471461) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (49188573/134217728:ℚ) (2037241326445,2037241326470) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (26308899/134217728:ℚ) (755632470554,755632470570) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw62,pw589,![pw603,pw604,pw605,pw606]⟩

private theorem check_11000101010 : CornerCheck form profiles criticalQ box_11000101010 :=
  cornerCheck_leaf box_11000101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt152 pt148 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11000101011 : RayRectangle := box_1100010101.half true true

private def pw607 := cornerPower qLo qHi (48592359/67108864:ℚ) (5994726720084,5994726720108) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (52070937/67108864:ℚ) (6689007886788,6689007886809) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (22710809/67108864:ℚ) (1795561160002,1795561160025) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (10843623/67108864:ℚ) (556333232534,556333232548) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw62,pw3,![pw607,pw608,pw609,pw610]⟩

private theorem check_11000101011 : CornerCheck form profiles criticalQ box_11000101011 :=
  cornerCheck_leaf box_11000101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1100010101 : CornerCheck form profiles criticalQ box_1100010101 :=
  cornerCheck_split box_1100010101 true check_11000101010 check_11000101011

private theorem check_110001010 : CornerCheck form profiles criticalQ box_110001010 :=
  cornerCheck_split box_110001010 false check_1100010100 check_1100010101

private def box_110001011 : RayRectangle := box_11000101.half false true

private def box_1100010110 : RayRectangle := box_110001011.half true false

private def pw611 := cornerPower qLo qHi (98662265/134217728:ℚ) (6139822438269,6139822438292) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (94275719/134217728:ℚ) (5712824147032,5712824147056) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (52332679/134217728:ℚ) (2247459259068,2247459259093) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (23164793/134217728:ℚ) (617593900842,617593900856) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw41,pw589,![pw611,pw612,pw613,pw614]⟩

private theorem check_1100010110 : CornerCheck form profiles criticalQ box_1100010110 :=
  cornerCheck_leaf box_1100010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt154 pt150 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1100010111 : RayRectangle := box_110001011.half true true

private def pw615 := cornerPower qLo qHi (25607305/33554432:ℚ) (6515497228428,6515497228450) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (24724343/33554432:ℚ) (6163027982901,6163027982924) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (12141431/33554432:ℚ) (1996506509872,1996506509897) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (4635785/33554432:ℚ) (434034313908,434034313920) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw615,pw616,pw617,pw618]⟩

private theorem check_1100010111 : CornerCheck form profiles criticalQ box_1100010111 :=
  cornerCheck_leaf box_1100010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_110001011 : CornerCheck form profiles criticalQ box_110001011 :=
  cornerCheck_split box_110001011 true check_1100010110 check_1100010111

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_split box_11000101 false check_110001010 check_110001011

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def box_110001100 : RayRectangle := box_11000110.half false false

private def box_1100011000 : RayRectangle := box_110001100.half true false

private def pw619 := cornerPower qLo qHi (96372857/134217728:ℚ) (5915548009203,5915548009226) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (79787911/134217728:ℚ) (4385307992631,4385307992658) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (63010695/134217728:ℚ) (3016513462457,3016513462484) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (29263993/134217728:ℚ) (894509323261,894509323279) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw347,pw547,![pw619,pw620,pw621,pw622]⟩

private theorem check_1100011000 : CornerCheck form profiles criticalQ box_1100011000 :=
  cornerCheck_leaf box_1100011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt149 pt139 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1100011001 : RayRectangle := box_110001100.half true true

private def pw623 := cornerPower qLo qHi (25034953/33554432:ℚ) (6286194854057,6286194854079) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (21102391/33554432:ℚ) (4794680414977,4794680415004) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (14810935/33554432:ℚ) (2735728310762,2735728310789) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (6160585/33554432:ℚ) (681184603586,681184603601) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw347,pw200,![pw623,pw624,pw625,pw626]⟩

private theorem check_1100011001 : CornerCheck form profiles criticalQ box_1100011001 :=
  cornerCheck_leaf box_1100011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_110001100 : CornerCheck form profiles criticalQ box_110001100 :=
  cornerCheck_split box_110001100 true check_1100011000 check_1100011001

private def box_110001101 : RayRectangle := box_11000110.half false true

private def box_1100011010 : RayRectangle := box_110001101.half true false

private def pw627 := cornerPower qLo qHi (101617359/134217728:ℚ) (6433836114777,6433836114799) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (74543409/134217728:ℚ) (3937309675033,3937309675060) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (66154801/134217728:ℚ) (3258536758160,3258536758188) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (26119887/134217728:ℚ) (747046253561,747046253577) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw13,pw547,![pw627,pw628,pw629,pw630]⟩

private theorem check_1100011010 : CornerCheck form profiles criticalQ box_1100011010 :=
  cornerCheck_leaf box_1100011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt158 pt140 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1100011011 : RayRectangle := box_110001101.half true true

private def pw631 := cornerPower qLo qHi (52692157/67108864:ℚ) (6815931092914,6815931092934) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (39582531/67108864:ℚ) (4331173885463,4331173885490) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (31193923/67108864:ℚ) (2969390388182,2969390388209) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (10749117/67108864:ℚ) (548667932464,548667932478) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw13,pw200,![pw631,pw632,pw633,pw634]⟩

private theorem check_1100011011 : CornerCheck form profiles criticalQ box_1100011011 :=
  cornerCheck_leaf box_1100011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt159 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_110001101 : CornerCheck form profiles criticalQ box_110001101 :=
  cornerCheck_split box_110001101 true check_1100011010 check_1100011011

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_split box_11000110 false check_110001100 check_110001101

private def box_11000111 : RayRectangle := box_1100011.half true true

private def box_110001110 : RayRectangle := box_11000111.half false false

private def box_1100011100 : RayRectangle := box_110001110.half true false

private def pw635 := cornerPower qLo qHi (103906767/134217728:ℚ) (6665089387685,6665089387706) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (89031217/134217728:ℚ) (5217381353571,5217381353597) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (55476785/134217728:ℚ) (2465199723941,2465199723968) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (20020687/134217728:ℚ) (490113312855,490113312868) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw347,pw589,![pw635,pw636,pw637,pw638]⟩

private theorem check_1100011100 : CornerCheck form profiles criticalQ box_1100011100 :=
  cornerCheck_leaf box_1100011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt156 pt159 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1100011101 : RayRectangle := box_110001110.half true true

private def pw639 := cornerPower qLo qHi (53836861/67108864:ℚ) (7052106129938,7052106129957) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (46826435/67108864:ℚ) (5653118970913,5653118970938) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (25854915/67108864:ℚ) (2205211499305,2205211499330) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (7699517/67108864:ℚ) (323320885214,323320885224) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw347,pw3,![pw639,pw640,pw641,pw642]⟩

private theorem check_1100011101 : CornerCheck form profiles criticalQ box_1100011101 :=
  cornerCheck_leaf box_1100011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt157 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_110001110 : CornerCheck form profiles criticalQ box_110001110 :=
  cornerCheck_split box_110001110 true check_1100011100 check_1100011101

private def box_110001111 : RayRectangle := box_11000111.half false true

private def box_1100011110 : RayRectangle := box_110001111.half true false

private def pw643 := cornerPower qLo qHi (109151269/134217728:ℚ) (7206100806336,7206100806355) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (83786715/134217728:ℚ) (4738726496232,4738726496258) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (58620891/134217728:ℚ) (2690282609137,2690282609164) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (16876581/134217728:ℚ) (373853100407,373853100419) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw13,pw589,![pw643,pw644,pw645,pw646]⟩

private theorem check_1100011110 : CornerCheck form profiles criticalQ box_1100011110 :=
  cornerCheck_leaf box_1100011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt162 pt161 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1100011111 : RayRectangle := box_110001111.half true true

private def pw647 := cornerPower qLo qHi (7057389/8388608:ℚ) (7604228373624,7604228373641) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (5525523/8388608:ℚ) (5159648685743,5159648685769) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (3428371/8388608:ℚ) (2421476528104,2421476528131) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (765933/8388608:ℚ) (225129743748,225129743756) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw647,pw648,pw649,pw650]⟩

private theorem check_1100011111 : CornerCheck form profiles criticalQ box_1100011111 :=
  cornerCheck_leaf box_1100011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt163 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_110001111 : CornerCheck form profiles criticalQ box_110001111 :=
  cornerCheck_split box_110001111 true check_1100011110 check_1100011111

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_split box_11000111 false check_110001110 check_110001111

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_split box_1100011 true check_11000110 check_11000111

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def pw651 := cornerPower qLo qHi (97038543/134217728:ℚ) (5980441979146,5980441979169) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (45567793/134217728:ℚ) (1804728389528,1804728389551) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (87510833/134217728:ℚ) (5076872798372,5076872798398) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (38318287/134217728:ℚ) (1371325009437,1371325009458) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw200,pw62,![pw651,pw652,pw653,pw654]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt135 pt52 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw655 := cornerPower qLo qHi (50402749/67108864:ℚ) (6352555756393,6352555756415) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (25094723/67108864:ℚ) (2103332885959,2103332885984) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (41871939/67108864:ℚ) (4734887129758,4734887129785) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (16848317/67108864:ℚ) (1118583680627,1118583680647) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw200,pw41,![pw655,pw656,pw657,pw658]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt137 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw659 := cornerPower qLo qHi (55647251/67108864:ℚ) (7431649465818,7431649465836) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (19850221/67108864:ℚ) (1450546950003,1450546950025) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (45016045/67108864:ℚ) (5310649137827,5310649137852) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (13704211/67108864:ℚ) (806293945389,806293945405) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw659,pw660,pw661,pw662]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt167 pt53 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw663 := cornerPower qLo qHi (6771213/8388608:ℚ) (7121334078486,7121334078505) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (3714547/8388608:ℚ) (2749574930158,2749574930185) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (4763123/8388608:ℚ) (4077737104292,4077737104319) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (1528333/8388608:ℚ) (672922039899,672922039914) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw200,pw13,![pw663,pw664,pw665,pw666]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt140 pt167 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw667 := cornerPower qLo qHi (29707103/33554432:ℚ) (8244645444135,8244645444149) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (12235937/33554432:ℚ) (2021193364602,2021193364627) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (20624545/33554432:ℚ) (4623741908689,4623741908716) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (4541279/33554432:ℚ) (420093937957,420093937969) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw667,pw668,pw669,pw670]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt169 pt168 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def pw671 := cornerPower qLo qHi (57936659/67108864:ℚ) (7922048305465,7922048305480) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (34338029/67108864:ℚ) (3457552168757,3457552168785) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (7605011/67108864:ℚ) (317053533590,317053533601) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw200,pw200,![pw671,pw672,pw672,pw673]⟩

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_leaf box_11001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt161 pt169 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw674 := cornerPower qLo qHi (63181161/67108864:ℚ) (9088374411154,9088374411162) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (29093527/67108864:ℚ) (2658794323175,2658794323202) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (37482135/67108864:ℚ) (3972600678048,3972600678075) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (4460905/67108864:ℚ) (136123605394,136123605401) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw3,pw200,![pw674,pw675,pw676,pw677]⟩

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_leaf box_11001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt171 pt170 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw678 := cornerPower qLo qHi (30851807/33554432:ℚ) (8753818740096,8753818740107) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (19479841/33554432:ℚ) (4223652203678,4223652203706) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (15285537/33554432:ℚ) (2875968580730,2875968580757) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (1491679/33554432:ℚ) (71946984170,71946984175) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw200,pw3,![pw678,pw679,pw680,pw681]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt165 pt171 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw682 := cornerPower qLo qHi (16737029/16777216:ℚ) (9962061495042,9962061495046) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (8428795/16777216:ℚ) (3358678848314,3358678848341) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (40187/16777216:ℚ) (702090168,702090171) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw682,pw683,pw683,pw684]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt173 pt172 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 false check_11001110 check_11001111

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

private def box_11010000 : RayRectangle := box_1101000.half false false

private def box_110100000 : RayRectangle := box_11010000.half true false

private def pw685 := cornerPower qLo qHi (26179657/33554432:ℚ) (6747817495975,6747817495996) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (28346295/33554432:ℚ) (7654129543934,7654129543951) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (9471927/33554432:ℚ) (1346982002907,1346982002928) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (3110985/33554432:ℚ) (230657909513,230657909521) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw62,pw416,![pw685,pw686,pw687,pw688]⟩

private theorem check_110100000 : CornerCheck form profiles criticalQ box_110100000 :=
  cornerCheck_leaf box_110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt108 pt155 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_110100001 : RayRectangle := box_11010000.half true true

private def pw689 := cornerPower qLo qHi (56126269/67108864:ℚ) (7533298460120,7533298460137) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (61314243/67108864:ℚ) (8666427774039,8666427774051) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (15176899/67108864:ℚ) (947879679000,947879679018) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (1600317/67108864:ℚ) (26809040062,26809040066) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw62,pw222,![pw689,pw690,pw691,pw692]⟩

private theorem check_110100001 : CornerCheck form profiles criticalQ box_110100001 :=
  cornerCheck_leaf box_110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_split box_11010000 true check_110100000 check_110100001

private def box_11010001 : RayRectangle := box_1101000.half false true

private def box_110100010 : RayRectangle := box_11010001.half true false

private def pw693 := cornerPower qLo qHi (54981565/67108864:ℚ) (7291237153203,7291237153221) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (54070339/67108864:ℚ) (7100641043005,7100641043024) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (20515907/67108864:ℚ) (1528399803118,1528399803140) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (4649917/67108864:ℚ) (145377767838,145377767845) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw41,pw416,![pw693,pw694,pw695,pw696]⟩

private theorem check_110100010 : CornerCheck form profiles criticalQ box_110100010 :=
  cornerCheck_leaf box_110100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt175 pt157 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_110100011 : RayRectangle := box_11010001.half true true

private def pw697 := cornerPower qLo qHi (7343565/8388608:ℚ) (8098716192044,8098716192058) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (7336499/8388608:ℚ) (8086368675806,8086368675821) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (2093619/8388608:ℚ) (1108145760043,1108145760062) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (3533/8388608:ℚ) (44656609,44656612) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw41,pw222,![pw697,pw698,pw699,pw700]⟩

private theorem check_110100011 : CornerCheck form profiles criticalQ box_110100011 :=
  cornerCheck_leaf box_110100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt176 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_split box_11010001 true check_110100010 check_110100011

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def box_11010010 : RayRectangle := box_1101001.half true false

private def box_110100100 : RayRectangle := box_11010010.half false false

private def pw701 := cornerPower qLo qHi (7200477/8388608:ℚ) (7850035202942,7850035202958) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (6431011/8388608:ℚ) (6562638031321,6562638031343) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (2760995/8388608:ℚ) (1718140258440,1718140258463) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (384733/8388608:ℚ) (75592622568,75592622573) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw347,pw416,![pw701,pw702,pw703,pw704]⟩

private theorem check_110100100 : CornerCheck form profiles criticalQ box_110100100 :=
  cornerCheck_leaf box_110100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt177 pt163 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_110100101 : RayRectangle := box_11010010.half false true

private def pw705 := cornerPower qLo qHi (60226067/67108864:ℚ) (8423916980993,8423916981005) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (48825837/67108864:ℚ) (6040443523213,6040443523236) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (23660013/67108864:ℚ) (1915951885507,1915951885531) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (1505811/67108864:ℚ) (24343437422,24343437426) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw13,pw416,![pw705,pw706,pw707,pw708]⟩

private theorem check_110100101 : CornerCheck form profiles criticalQ box_110100101 :=
  cornerCheck_leaf box_110100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt179 pt165 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_11010010 : CornerCheck form profiles criticalQ box_11010010 :=
  cornerCheck_split box_11010010 false check_110100100 check_110100101

private def box_11010011 : RayRectangle := box_1101001.half true true

private def pw709 := cornerPower qLo qHi (31996511/33554432:ℚ) (9274165788039,9274165788046) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (26723745/33554432:ℚ) (6971438160920,6971438160940) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (9946529/33554432:ℚ) (1455511483355,1455511483377) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (1557921/33554432:ℚ) (77076311780,77076311786) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw13,pw222,![pw709,pw710,pw711,pw712]⟩

private theorem check_11010011 : CornerCheck form profiles criticalQ box_11010011 :=
  cornerCheck_leaf box_11010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt178 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_split box_1101001 true check_11010010 check_11010011

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw713 := cornerPower qLo qHi (33141215/33554432:ℚ) (9805518854492,9805518854496) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (33967649/33554432:ℚ) (10195887215104,10195887215109) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (4607521/33554432:ℚ) (429847558408,429847558420) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw713,pw714,pw715,pw715]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt111 pt178 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw716 := cornerPower qLo qHi (17881733/16777216:ℚ) (11063362739374,11063362739385) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (15672699/16777216:ℚ) (8976829690002,8976829690012) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (3089787/16777216:ℚ) (684515454081,684515454097) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw716,pw717,pw718,pw718]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt178 pt182 pt181 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw719 := cornerPower qLo qHi (65470569/67108864:ℚ) (9615843224690,9615843224696) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (43581335/67108864:ℚ) (5044896356548,5044896356574) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (26804119/67108864:ℚ) (2334899874457,2334899874483) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (1638295/67108864:ℚ) (27824401389,27824401394) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw200,pw416,![pw719,pw720,pw721,pw722]⟩

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_leaf box_11011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt180 pt173 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def pw723 := cornerPower qLo qHi (17309381/16777216:ℚ) (10507386152361,10507386152368) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (12050747/16777216:ℚ) (5918770414062,5918770414086) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (5759291/16777216:ℚ) (1836628328833,1836628328857) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (1564987/16777216:ℚ) (232893362326,232893362334) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw200,pw222,![pw723,pw724,pw725,pw726]⟩

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_leaf box_11011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt181 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def pw727 := cornerPower qLo qHi (37241013/33554432:ℚ) (11796516490709,11796516490725) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (21479243/33554432:ℚ) (4931099389637,4931099389663) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (13090635/33554432:ℚ) (2249492152753,2249492152778) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (4702027/33554432:ℚ) (443905309000,443905309012) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw3,pw222,![pw727,pw728,pw729,pw730]⟩

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_leaf box_1101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt185 pt174 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def pw731 := cornerPower qLo qHi (1281499/1048576:ℚ) (13742929895263,13742929895296) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (815653/1048576:ℚ) (6715670002636,6715670002657) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (291365/1048576:ℚ) (1313721303219,1313721303240) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw731,pw732,pw733,pw733]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt183 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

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

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw734 := cornerPower qLo qHi (107527547/134217728:ℚ) (7036938116731,7036938116751) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (35078789/134217728:ℚ) (1192171862201,1192171862222) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (93799045/134217728:ℚ) (5667110246150,5667110246175) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (32030075/134217728:ℚ) (1032176647551,1032176647570) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw3,pw62,![pw734,pw735,pw736,pw737]⟩

private def pw738 := cornerPower qLo qHi (128505555/134217728:ℚ) (9333902454860,9333902454867) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (14100781/134217728:ℚ) (281195555288,281195555298) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (106375469/134217728:ℚ) (6917813986472,6917813986492) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (19453651/134217728:ℚ) (468295048715,468295048728) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw222,pw62,![pw738,pw739,pw740,pw741]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt188 pt58 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw742 := cornerPower qLo qHi (66136255/67108864:ℚ) (9771267011309,9771267011314) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (9361217/67108864:ℚ) (440704690562,440704690575) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (51304257/67108864:ℚ) (6533582735066,6533582735088) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (7415999/67108864:ℚ) (304655249659,304655249669) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw222,pw41,![pw742,pw743,pw744,pw745]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt188 pt168 pt189 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw746 := cornerPower qLo qHi (34951605/33554432:ℚ) (10667954344256,10667954344264) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (6991435/33554432:ℚ) (832433577381,832433577398) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (23768651/33554432:ℚ) (5789742160080,5789742160104) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (1397173/33554432:ℚ) (64857429441,64857429446) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw222,pw13,![pw746,pw747,pw748,pw749]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt170 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw750 := cornerPower qLo qHi (138994559/134217728:ℚ) (10569934083119,10569934083126) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (3611777/134217728:ℚ) (32468923036,32468923040) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (112663681/134217728:ℚ) (7577077441744,7577077441761) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (13165439/134217728:ℚ) (252211085309,252211085319) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw246,pw62,![pw750,pw751,pw752,pw753]⟩

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_leaf box_111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt189 pt64 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def box_1110010010 : RayRectangle := box_111001001.half true false

private def pw754 := cornerPower qLo qHi (274222163/268435456:ℚ) (10343820851153,10343820851158) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (2601901/268435456:ℚ) (6435764833,6435764836) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (229094317/268435456:ℚ) (7778826128286,7778826128302) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (30952531/268435456:ℚ) (325894774722,325894774733) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw246,pw80,![pw754,pw755,pw756,pw757]⟩

private def pw758 := cornerPower qLo qHi (295200171/268435456:ℚ) (11625779002275,11625779002289) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (18376107/268435456:ℚ) (142617979202,142617979209) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (241670741/268435456:ℚ) (8466436585224,8466436585237) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw0,pw80,![pw758,pw759,pw760,pw759]⟩

private theorem check_1110010010 : CornerCheck form profiles criticalQ box_1110010010 :=
  cornerCheck_leaf box_1110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt193 pt67 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1110010011 : RayRectangle := box_111001001.half true true

private def pw761 := cornerPower qLo qHi (149483563/134217728:ℚ) (11861788742265,11861788742282) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (6877227/134217728:ℚ) (90109358806,90109358812) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (118951893/134217728:ℚ) (8258228665466,8258228665480) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw0,pw62,![pw761,pw762,pw763,pw762]⟩

private theorem check_1110010011 : CornerCheck form profiles criticalQ box_1110010011 :=
  cornerCheck_leaf box_1110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt193 pt192 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_split box_111001001 true check_1110010010 check_1110010011

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw764 := cornerPower qLo qHi (71380757/67108864:ℚ) (11027548980198,11027548980208) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (4116715/67108864:ℚ) (119856711366,119856711372) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (54448363/67108864:ℚ) (7179484040932,7179484040951) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (4271893/67108864:ℚ) (127096038535,127096038542) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw246,pw41,![pw764,pw765,pw766,pw767]⟩

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_leaf box_111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt189 pt190 pt192 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pw768 := cornerPower qLo qHi (76625259/67108864:ℚ) (12339037055471,12339037055492) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (1127787/67108864:ℚ) (15395732318,15395732321) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (57592469/67108864:ℚ) (7847584473471,7847584473487) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw0,pw41,![pw768,pw769,pw770,pw769]⟩

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_leaf box_111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt196 pt195 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw771 := cornerPower qLo qHi (40196107/33554432:ℚ) (13314201043661,13314201043690) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (1746933/33554432:ℚ) (92414986743,92414986749) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (26912757/33554432:ℚ) (7049750471160,7049750471180) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw771,pw772,pw773,pw772]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt191 pt197 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw774 := cornerPower qLo qHi (73670165/67108864:ℚ) (11593367770033,11593367770048) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (18604523/67108864:ℚ) (1308941258750,1308941258771) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (43770347/67108864:ℚ) (5079618802229,5079618802255) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (1827307/67108864:ℚ) (33081395368,33081395372) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw222,pw200,![pw774,pw775,pw776,pw777]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt172 pt191 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw778 := cornerPower qLo qHi (1209955/1048576:ℚ) (12546887893238,12546887893260) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (362909/1048576:ℚ) (1860569224198,1860569224222) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (625053/1048576:ℚ) (4404389925514,4404389925541) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (100765/1048576:ℚ) (244136758640,244136758649) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw222,pw3,![pw778,pw779,pw780,pw781]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt174 pt199 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def pw782 := cornerPower qLo qHi (21981531/16777216:ℚ) (15345335774433,15345335774480) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (3184293/16777216:ℚ) (717995411035,717995411051) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (11572901/16777216:ℚ) (5551124400156,5551124400181) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw782,pw783,pw784,pw783]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt200 pt198 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw785 := cornerPower qLo qHi (42485515/33554432:ℚ) (14535982265316,14535982265356) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (16234741/33554432:ℚ) (3164128760434,3164128760462) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (7846133/33554432:ℚ) (999399936142,999399936160) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw222,pw222,![pw785,pw786,pw786,pw787]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_leaf box_111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt186 pt200 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw788 := cornerPower qLo qHi (47730017/33554432:ℚ) (17480962916044,17480962916113) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (10990239/33554432:ℚ) (1704907853750,1704907853774) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (19378847/33554432:ℚ) (4188997852130,4188997852157) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw0,pw222,![pw788,pw789,pw790,pw789]⟩

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_leaf box_111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt200 pt202 pt201 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def pw791 := cornerPower qLo qHi (12874243/8388608:ℚ) (19717571751898,19717571751991) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (3902973/8388608:ℚ) (2973896917531,2973896917558) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw791,pw792,pw792,pw792]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt187 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)], ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)], ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)], ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)], ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)], ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)], ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)], ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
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

end HlawkaCompactBox00Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)], ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)], ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)], ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)], ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)], ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)], ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)], ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaCompactBox00Chart2.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox00Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

