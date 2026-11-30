-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_11_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:49.44839+00:00
-- url     : https://prove2.me/submissions/c8699365-fabb-45c9-8443-4742104fb26c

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

namespace HlawkaCompactBox11Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1599797/4194304:ℚ), (-37089/1048576:ℚ), (418145/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)],
  cornerProfileOf 0 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)],
  cornerProfileOf 0 ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)],
  cornerProfileOf 0 ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)] ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)],
  cornerProfileOf 0 ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)],
  cornerProfileOf 0 ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)] ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)],
  cornerProfileOf 0 ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)],
  cornerProfileOf 0 ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]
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

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (690539/1048576:ℚ) (5157856504057,5157856504083) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1406613/1048576:ℚ) (15929463058164,15929463058217) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (7272465/16777216:ℚ) (2658263191430,2658263191457) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (17893359/16777216:ℚ) (11074765484742,11074765484753) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (15661073/16777216:ℚ) (8966277702759,8966277702768) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1676491/4194304:ℚ) (2337625463470,2337625463496) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4614965/4194304:ℚ) (11635617258950,11635617258965) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3773643/4194304:ℚ) (8457687983769,8457687983782) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2929805/16777216:ℚ) (629197153988,629197154003) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13847411/16777216:ℚ) (7377195520411,7377195520429) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (11318413/16777216:ℚ) (5358897507217,5358897507242) (by decide +kernel)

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

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (295413/2097152:ℚ) (447589030738,447589030750) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1801739/2097152:ℚ) (7861233489445,7861233489460) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (2392565/2097152:ℚ) (12322915895237,12322915895258) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (1412855/16777216:ℚ) (198045029596,198045029604) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9801463/16777216:ℚ) (4266028990996,4266028991023) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6975753/16777216:ℚ) (2488428357692,2488428357718) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15364361/16777216:ℚ) (8698530378069,8698530378080) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw23 := cornerPower qLo qHi (10768771/33554432:ℚ) (1650776453231,1650776453254) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (31174269/33554432:ℚ) (8899276932536,8899276932546) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (35934595/33554432:ℚ) (11147385536733,11147385536744) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (2083451/33554432:ℚ) (122180865779,122180865786) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (23082373/33554432:ℚ) (5527032712977,5527032713002) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (27249275/33554432:ℚ) (7189975495049,7189975495068) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (18860667/33554432:ℚ) (4012857370975,4012857371002) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half true false

private def pw32 := cornerPower qLo qHi (17761383/67108864:ℚ) (1216175421988,1216175422008) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (57736089/67108864:ℚ) (7878624404836,7878624404852) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (76481639/67108864:ℚ) (12302401311230,12302401311251) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6426111/33554432:ℚ) (728301613771,728301613787) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (27128321/33554432:ℚ) (7139457379455,7139457379474) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (31591935/33554432:ℚ) (9088992046370,9088992046379) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (14814719/33554432:ℚ) (2736836191619,2736836191646) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (9076063/67108864:ℚ) (419617895676,419617895688) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (49644193/67108864:ℚ) (6201693367848,6201693367870) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (67796319/67108864:ℚ) (10162847392828,10162847392832) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (25853279/67108864:ℚ) (2204990341950,2204990341975) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw30,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw46.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010100 : CornerCheck form profiles criticalQ box_0010100 :=
  cornerCheck_leaf box_0010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0010101 : RayRectangle := box_001010.half true true

private def pw47 := cornerPower qLo qHi (1748153/8388608:ℚ) (832655703743,832655703760) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6640455/8388608:ℚ) (6904605774797,6904605774818) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (10136761/8388608:ℚ) (13498908961118,13498908961148) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw47,pw48,pw49,pw47]⟩

private def pw50 := cornerPower qLo qHi (82811/1048576:ℚ) (178879267146,178879267153) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (703621/1048576:ℚ) (5313584864023,5313584864048) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1131387/1048576:ℚ) (11280325368945,11280325368957) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (344955/1048576:ℚ) (1716804004701,1716804004724) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw50,pw51,pw52,pw53]⟩

private def gap5Cap : ℚ := pw45.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010101 : CornerCheck form profiles criticalQ box_0010101 :=
  cornerCheck_leaf box_0010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_split box_001010 true check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def box_0010110 : RayRectangle := box_001011.half true false

private def pw54 := cornerPower qLo qHi (390743/67108864:ℚ) (2869361373,2869361376) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (41552297/67108864:ℚ) (4677726420666,4677726420693) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (59110999/67108864:ℚ) (8178058248531,8178058248545) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33945175/67108864:ℚ) (3395065761845,3395065761872) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw54,pw55,pw56,pw57]⟩

private def gap6Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010110 : CornerCheck form profiles criticalQ box_0010110 :=
  cornerCheck_leaf box_0010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt10 pt7 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0010111 : RayRectangle := box_001011.half true true

private def pw58 := cornerPower qLo qHi (423177/8388608:ℚ) (87909864118,87909864124) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (4617481/8388608:ℚ) (3881891044788,3881891044815) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (7965431/8388608:ℚ) (9212320944356,9212320944364) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3771127/8388608:ℚ) (2816250711943,2816250711970) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw58,pw59,pw60,pw61]⟩

private theorem check_0010111 : CornerCheck form profiles criticalQ box_0010111 :=
  cornerCheck_leaf box_0010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_split box_001011 true check_0010110 check_0010111

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw62 := cornerPower qLo qHi (758475/16777216:ℚ) (73888407620,73888407625) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (11824437/16777216:ℚ) (5743567246918,5743567246943) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (9147083/16777216:ℚ) (3823506176886,3823506176913) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (13341387/16777216:ℚ) (6954505477524,6954505477544) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (2259209/33554432:ℚ) (138915680984,138915680991) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (19036425/33554432:ℚ) (4072288138571,4072288138598) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (22906615/33554432:ℚ) (5460478374704,5460478374730) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw66,pw67,pw68,pw68]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw69 := cornerPower qLo qHi (6601869/33554432:ℚ) (760124865846,760124865862) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (14990477/33554432:ℚ) (2788476804076,2788476804103) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (18563955/33554432:ℚ) (3913261008972,3913261008999) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (26952563/33554432:ℚ) (7066284202747,7066284202767) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw69,pw70,pw71,pw72]⟩

private def gap7Cap : ℚ := pw30.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt5 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw73 := cornerPower qLo qHi (8294577/67108864:ℚ) (363811818297,363811818308) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (33460401/67108864:ℚ) (3318540115447,3318540115474) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (50425679/67108864:ℚ) (6357136912466,6357136912488) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (42037071/67108864:ℚ) (4764517506592,4764517506619) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw73,pw74,pw75,pw76]⟩

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt13 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half false false

private def pw77 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3951917/67108864:ℚ) (112341543922,112341543928) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (37506349/67108864:ℚ) (3976669026707,3976669026734) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (54768339/67108864:ℚ) (7246470964494,7246470964512) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (37991123/67108864:ℚ) (4058441803828,4058441803856) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw77,pw30,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (1932019/16777216:ℚ) (325223728057,325223728068) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (8223475/16777216:ℚ) (3229931774293,3229931774320) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14845197/16777216:ℚ) (8237296758391,8237296758404) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8553741/16777216:ℚ) (3437932520370,3437932520398) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw77,pw15,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-3/8:ℚ) pw86.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw86 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111010 : CornerCheck form profiles criticalQ box_00111010 :=
  cornerCheck_leaf box_00111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt14 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111011 : RayRectangle := box_0011101.half false true

private def pw87 := cornerPower qLo qHi (754421/4194304:ℚ) (659370956244,659370956259) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1802997/4194304:ℚ) (2623311616370,2623311616397) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3439883/4194304:ℚ) (7303129462399,7303129462417) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (2391307/4194304:ℚ) (4104215990982,4104215991010) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw87,pw88,pw89,pw90]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (-3/8:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111011 : CornerCheck form profiles criticalQ box_00111011 :=
  cornerCheck_leaf box_00111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_split box_0011101 false check_00111010 check_00111011

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw91 := cornerPower qLo qHi (4430539/33554432:ℚ) (403973659313,403973659325) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (17013451/33554432:ℚ) (3408030397050,3408030397078) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (20735285/33554432:ℚ) (4663152568630,4663152568657) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (24929589/33554432:ℚ) (6244313852447,6244313852470) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (12637237/67108864:ℚ) (709087283688,709087283703) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (29414453/67108864:ℚ) (2705429008989,2705429009016) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (46083019/67108864:ℚ) (5511532375742,5511532375767) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw95,pw96,pw97,pw97]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw98 := cornerPower qLo qHi (16979897/67108864:ℚ) (1132461161549,1132461161569) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (25368505/67108864:ℚ) (2139819286333,2139819286359) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (41740359/67108864:ℚ) (4711326010782,4711326010809) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (50128967/67108864:ℚ) (6297951424017,6297951424040) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw98,pw99,pw100,pw101]⟩

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt17 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw102 := cornerPower qLo qHi (20365313/134217728:ℚ) (503552110929,503552110943) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (62308353/134217728:ℚ) (2963395883862,2963395883889) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (105463807/134217728:ℚ) (6824081755067,6824081755087) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (80297983/134217728:ℚ) (4429824803727,4429824803754) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw13,pw45,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (29050633/134217728:ℚ) (884194655452,884194655470) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (54216457/134217728:ℚ) (2377026068803,2377026068829) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (96778487/134217728:ℚ) (5955059489834,5955059489858) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (88389879/134217728:ℚ) (5157938542037,5157938542063) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw111.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw111 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_leaf box_001111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw112 := cornerPower qLo qHi (4103349/16777216:ℚ) (1073164634040,1073164634059) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (6200501/16777216:ℚ) (2064579567248,2064579567273) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (12673867/16777216:ℚ) (6411129185297,6411129185320) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (10576715/16777216:ℚ) (4813073566927,4813073566953) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw112,pw113,pw114,pw115]⟩

private def gap11Cap : ℚ := pw110.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw110 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_leaf box_001111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt21 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw116 := cornerPower qLo qHi (37735953/134217728:ℚ) (1338440857751,1338440857772) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (46124561/134217728:ℚ) (1839803073640,1839803073664) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (88093167/134217728:ℚ) (5130522742206,5130522742232) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (96481775/134217728:ℚ) (5926147924887,5926147924911) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw116,pw117,pw118,pw119]⟩

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt26 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def box_00111111100 : RayRectangle := box_0011111110.half true false

private def pw120 := cornerPower qLo qHi (61877425/268435456:ℚ) (976992611607,976992611625) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (103820465/268435456:ℚ) (2218772477047,2218772477072) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (198169423/268435456:ℚ) (6181541896151,6181541896174) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (173003599/268435456:ℚ) (4984405197860,4984405197886) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw30,pw110,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (33393293/134217728:ℚ) (1102665785183,1102665785203) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (50170509/134217728:ℚ) (2102075183678,2102075183703) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (92435827/134217728:ℚ) (5537125080542,5537125080567) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw124,pw125,pw126,pw126]⟩

private def pw127 := cornerPower qLo qHi (70562745/268435456:ℚ) (1203102605732,1203102605752) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (95728569/268435456:ℚ) (1950996400261,1950996400285) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (189484103/268435456:ℚ) (5757677313816,5757677313840) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (181095495/268435456:ℚ) (5358939109117,5358939109142) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw45,pw110,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap12Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw132.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw132 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111100 : CornerCheck form profiles criticalQ box_00111111100 :=
  cornerCheck_leaf box_00111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_00111111101 : RayRectangle := box_0011111110.half true true

private def pw133 := cornerPower qLo qHi (9292363/33554432:ℚ) (1306734347917,1306734347937) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (11389515/33554432:ℚ) (1804117458141,1804117458165) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (24262069/33554432:ℚ) (5981392731630,5981392731654) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (22164917/33554432:ℚ) (5182913468874,5182913468900) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw133,pw134,pw135,pw136]⟩

private def gap13Cap : ℚ := pw131.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111101 : CornerCheck form profiles criticalQ box_00111111101 :=
  cornerCheck_leaf box_00111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt27 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_split box_0011111110 true check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw137 := cornerPower qLo qHi (79248065/268435456:ℚ) (1446124548300,1446124548322) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (87636673/268435456:ℚ) (1696149565968,1696149565992) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (180798783/268435456:ℚ) (5345029431551,5345029431576) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (189187391/268435456:ℚ) (5743393977886,5743393977910) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw110,![pw137,pw138,pw139,pw140]⟩

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt28 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw141 := cornerPower qLo qHi (74905405/268435456:ℚ) (1322552535220,1322552535241) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (91682621/268435456:ℚ) (1821928019852,1821928019876) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (185141443/268435456:ℚ) (5549937835751,5549937835776) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw110,pw110,![pw141,pw142,pw143,pw143]⟩

private def pw144 := cornerPower qLo qHi (19670391/67108864:ℚ) (1429774206594,1429774206616) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (21767543/67108864:ℚ) (1678804525420,1678804525443) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (47438473/67108864:ℚ) (5770675972918,5770675972942) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (45341321/67108864:ℚ) (5371598230357,5371598230382) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw110,pw15,![pw144,pw145,pw146,pw147]⟩

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw148 := cornerPower qLo qHi (153586969/536870912:ℚ) (1375777830426,1375777830447) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (178752793/536870912:ℚ) (1749826160963,1749826160987) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (374895335/536870912:ℚ) (5659909737636,5659909737661) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (366506727/536870912:ℚ) (5460499320300,5460499320325) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw110,pw131,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (162272289/536870912:ℚ) (1501111835560,1501111835582) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (170660897/536870912:ℚ) (1625950582809,1625950582831) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (366210015/536870912:ℚ) (5453494424939,5453494424964) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (374598623/536870912:ℚ) (5652811459443,5652811459468) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw131,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw157 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap14Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw157.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw157 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt36 pt33 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def pw158 := cornerPower qLo qHi (2594507/8388608:ℚ) (1556852796586,1556852796609) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (5794101/8388608:ℚ) (5562761517342,5562761517367) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw158,pw158,pw159,pw159]⟩

private def gap15Cap : ℚ := pw156.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw156 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_leaf box_0011111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 false check_001111111110 check_001111111111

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

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw160 := cornerPower qLo qHi (494839/4194304:ℚ) (337943557853,337943557863) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2591991/4194304:ℚ) (4663381762776,4663381762803) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (5796617/4194304:ℚ) (16699771652307,16699771652368) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw160,pw161,pw160,pw162]⟩

private def pw163 := cornerPower qLo qHi (5755515/16777216:ℚ) (1834720146210,1834720146234) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (2633093/16777216:ℚ) (531236673449,531236673463) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (19410309/16777216:ℚ) (12599346582340,12599346582363) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw163,pw163,pw164,pw165]⟩

private def gap16Cap : ℚ := pw13.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw166 := cornerPower qLo qHi (197563/524288:ℚ) (2129075050453,2129075050478) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (851013/524288:ℚ) (21548778650064,21548778650179) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw166,pw166,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (10098175/16777216:ℚ) (4472519240822,4472519240850) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1709567/16777216:ℚ) (267904906619,267904906629) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (23456257/16777216:ℚ) (17008795706696,17008795706760) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw168,pw169,pw169,pw170]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half false false

private def pw171 := cornerPower qLo qHi (3584185/16777216:ℚ) (866069838549,866069838566) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (7778489/16777216:ℚ) (2957334443937,2957334443964) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (4804423/16777216:ℚ) (1377972946567,1377972946588) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (17387335/16777216:ℚ) (10582486487849,10582486487856) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (10944529/33554432:ℚ) (1693682628778,1693682628801) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (14221295/33554432:ℚ) (2565127444678,2565127444705) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (30998511/33554432:ℚ) (8819885207318,8819885207328) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw175,pw175,pw176,pw177]⟩

private def gap18Cap : ℚ := pw30.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt17 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half false true

private def pw178 := cornerPower qLo qHi (15287189/33554432:ℚ) (2876461239478,2876461239505) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6898581/33554432:ℚ) (814978995232,814978995249) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (9878635/33554432:ℚ) (1439796072647,1439796072668) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (35044459/33554432:ℚ) (10712908602239,10712908602247) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw178,pw179,pw180,pw181]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 false check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def box_01101000 : RayRectangle := box_0110100.half false false

private def pw182 := cornerPower qLo qHi (8773199/33554432:ℚ) (1192926448839,1192926448859) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (12967503/33554432:ℚ) (2216048347150,2216048347176) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16392625/33554432:ℚ) (3213038775705,3213038775732) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (28975537/33554432:ℚ) (7925172580647,7925172580662) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (21322557/67108864:ℚ) (1624736048213,1624736048236) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (37397699/67108864:ℚ) (3958426074975,3958426075003) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (54174915/67108864:ℚ) (7122419896847,7122419896866) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw186,pw186,pw187,pw188]⟩

private def gap20Cap : ℚ := pw45.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt24 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half false true

private def pw189 := cornerPower qLo qHi (25665217/67108864:ℚ) (2179622402587,2179622402612) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (17276609/67108864:ℚ) (1163985867757,1163985867777) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33055039/67108864:ℚ) (3255045955581,3255045955609) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (58220863/67108864:ℚ) (7983729879844,7983729879859) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw189,pw190,pw191,pw192]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 false check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw193 := cornerPower qLo qHi (46421273/134217728:ℚ) (1858596623640,1858596623664) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (38032665/134217728:ℚ) (1355159249611,1355159249632) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (79407847/134217728:ℚ) (4352245709134,4352245709162) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (104573671/134217728:ℚ) (6733018860687,6733018860708) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw193,pw194,pw195,pw196]⟩

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt28 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw197 := cornerPower qLo qHi (42078613/134217728:ℚ) (1590660769934,1590660769957) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (83750507/134217728:ℚ) (4735481194295,4735481194322) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (100527723/134217728:ℚ) (6324833656741,6324833656763) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw197,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (87933385/268435456:ℚ) (1705260481388,1705260481411) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (79544777/268435456:ℚ) (1454715597650,1454715597672) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (172113463/268435456:ℚ) (4943818936904,4943818936930) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (197279287/268435456:ℚ) (6137591353894,6137591353917) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw45,pw110,![pw200,pw201,pw202,pw203]⟩

private def gap22Cap : ℚ := pw110.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw110 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt33 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def pw204 := cornerPower qLo qHi (83590725/268435456:ℚ) (1573723276569,1573723276592) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (176456123/268435456:ℚ) (5142980131885,5142980131911) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (193233339/268435456:ℚ) (5939285583187,5939285583211) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw110,pw110,![pw204,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (21841721/67108864:ℚ) (1687881001611,1687881001634) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (19744569/67108864:ℚ) (1438329345651,1438329345673) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (45267143/67108864:ℚ) (5357676424954,5357676424979) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (47364295/67108864:ℚ) (5756380734960,5756380734984) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw110,pw15,![pw207,pw208,pw209,pw210]⟩

private def gap23Cap : ℚ := pw131.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_leaf box_011010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt38 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def pw211 := cornerPower qLo qHi (11463693/33554432:ℚ) (1822776074688,1822776074712) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (9366541/33554432:ℚ) (1323306043223,1323306043244) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (22090739/33554432:ℚ) (5155448668023,5155448668049) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (24187891/33554432:ℚ) (5952433975587,5952433975611) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw211,pw212,pw213,pw214]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw132.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw132 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_leaf box_011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt51 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw215 := cornerPower qLo qHi (6274679/16777216:ℚ) (2103863359978,2103863360003) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (4177527/16777216:ℚ) (1104075169652,1104075169671) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (10502537/16777216:ℚ) (4759681937937,4759681937964) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (12599689/16777216:ℚ) (6351758124519,6351758124542) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw215,pw216,pw217,pw218]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw111.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw111 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt54 pt49 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw219 := cornerPower qLo qHi (920043/2097152:ℚ) (2709354862066,2709354862093) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (395755/2097152:ℚ) (711483138308,711483138323) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1177109/2097152:ℚ) (4003782139223,4003782139251) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1701397/2097152:ℚ) (7178719358219,7178719358238) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw219,pw220,pw221,pw222]⟩

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt55 pt48 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw223 := cornerPower qLo qHi (4765837/8388608:ℚ) (4081420332486,4081420332514) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (571533/8388608:ℚ) (141548651102,141548651109) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (3622771/8388608:ℚ) (2642682452900,2642682452926) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7817075/8388608:ℚ) (8941859446793,8941859446803) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw223,pw224,pw225,pw226]⟩

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt56 pt45 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw227 := cornerPower qLo qHi (6937167/8388608:ℚ) (7399941884351,7399941884369) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1451441/8388608:ℚ) (620057702045,620057702060) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (9840049/8388608:ℚ) (12878034015672,12878034015697) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw227,pw228,pw228,pw229]⟩

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt57 pt42 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half false false

private def box_1000000 : RayRectangle := box_100000.half true false

private def pw230 := cornerPower qLo qHi (10209065/67108864:ℚ) (505623564681,505623564694) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (48511191/67108864:ℚ) (5978863441003,5978863441027) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (85706537/67108864:ℚ) (14735911412046,14735911412088) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw230,pw231,pw232,pw230]⟩

private def pw233 := cornerPower qLo qHi (1523745/67108864:ℚ) (24804558866,24804558870) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (40419295/67108864:ℚ) (4477187467514,4477187467541) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (77021217/67108864:ℚ) (12440249251866,12440249251888) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (18300961/67108864:ℚ) (1275252442940,1275252442961) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw35,pw30,![pw233,pw234,pw235,pw236]⟩

private theorem check_1000000 : CornerCheck form profiles criticalQ box_1000000 :=
  cornerCheck_leaf box_1000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt59 pt12 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1000001 : RayRectangle := box_100000.half true true

private def pw237 := cornerPower qLo qHi (3216453/33554432:ℚ) (243174195323,243174195332) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (21949371/33554432:ℚ) (5103255702970,5103255702996) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (45159493/33554432:ℚ) (16012488859275,16012488859329) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw237,pw238,pw239,pw237]⟩

private def pw240 := cornerPower qLo qHi (1126207/33554432:ℚ) (46084680739,46084680743) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (17903423/33554432:ℚ) (3694879908518,3694879908546) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (40816833/33554432:ℚ) (13641544018247,13641544018278) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (7262401/33554432:ℚ) (884145016552,884145016569) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw240,pw241,pw242,pw243]⟩

private theorem check_1000001 : CornerCheck form profiles criticalQ box_1000001 :=
  cornerCheck_leaf box_1000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt61 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_split box_100000 true check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half false true

private def box_1000010 : RayRectangle := box_100001.half true false

private def pw244 := cornerPower qLo qHi (7161575/67108864:ℚ) (288256336212,288256336222) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (32327399/67108864:ℚ) (3142211646491,3142211646518) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (68335897/67108864:ℚ) (10291343859202,10291343859207) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (26392857/67108864:ℚ) (2278374064963,2278374064989) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw244,pw245,pw246,pw247]⟩

private theorem check_1000010 : CornerCheck form profiles criticalQ box_1000010 :=
  cornerCheck_leaf box_1000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt60 pt14 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1000011 : RayRectangle := box_100001.half true true

private def pw248 := cornerPower qLo qHi (5468867/33554432:ℚ) (564005428424,564005428438) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (13857475/33554432:ℚ) (2461898413535,2461898413561) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (36474173/33554432:ℚ) (11413845960194,11413845960207) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (11308349/33554432:ℚ) (1783782388775,1783782388798) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw248,pw249,pw250,pw251]⟩

private theorem check_1000011 : CornerCheck form profiles criticalQ box_1000011 :=
  cornerCheck_leaf box_1000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_split box_100001 true check_1000010 check_1000011

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 false check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw252 := cornerPower qLo qHi (279853/16777216:ℚ) (15214918425,15214918429) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (8668461/16777216:ℚ) (3511298801689,3511298801717) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (24885971/16777216:ℚ) (18681019338461,18681019338542) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw252,pw253,pw254,pw252]⟩

private def pw255 := cornerPower qLo qHi (4622513/16777216:ℚ) (1296199389060,1296199389080) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (20543311/16777216:ℚ) (13784731637793,13784731637826) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3766095/16777216:ℚ) (936765655679,936765655697) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw255,pw255,pw256,pw257]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half false false

private def pw258 := cornerPower qLo qHi (11504235/67108864:ℚ) (611001287470,611001287485) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (28281451/67108864:ℚ) (2542132166835,2542132166862) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (63993237/67108864:ℚ) (9274215173614,9274215173621) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (30438805/67108864:ℚ) (2856271573417,2856271573444) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw77,pw30,![pw258,pw259,pw260,pw261]⟩

private theorem check_10010000 : CornerCheck form profiles criticalQ box_10010000 :=
  cornerCheck_leaf box_10010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt63 pt20 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10010001 : RayRectangle := box_1001000.half false true

private def box_100100010 : RayRectangle := box_10010001.half true false

private def pw262 := cornerPower qLo qHi (19232311/134217728:ℚ) (459878241166,459878241178) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (61175351/134217728:ℚ) (2878444341807,2878444341834) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (123374025/134217728:ℚ) (8750086074439,8750086074450) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (64653769/134217728:ℚ) (3142132384127,3142132384155) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw77,pw45,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (27917631/134217728:ℚ) (830165018935,830165018952) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (53083455/134217728:ℚ) (2298776480828,2298776480853) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (114688705/134217728:ℚ) (7794066823508,7794066823524) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (72745665/134217728:ℚ) (3787874600144,3787874600172) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw13,pw45,![pw266,pw267,pw268,pw269]⟩

private theorem check_100100010 : CornerCheck form profiles criticalQ box_100100010 :=
  cornerCheck_leaf box_100100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt68 pt21 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_100100011 : RayRectangle := box_10010001.half true true

private def pw270 := cornerPower qLo qHi (15846895/67108864:ℚ) (1015053447142,1015053447160) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (24235503/67108864:ℚ) (1990338507917,1990338507942) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (59650577/67108864:ℚ) (8296692916347,8296692916361) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (34484753/67108864:ℚ) (3480997459884,3480997459912) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw270,pw271,pw272,pw273]⟩

private theorem check_100100011 : CornerCheck form profiles criticalQ box_100100011 :=
  cornerCheck_leaf box_100100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt67 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_10010001 : CornerCheck form profiles criticalQ box_10010001 :=
  cornerCheck_split box_10010001 true check_100100010 check_100100011

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_split box_1001000 false check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def box_10010010 : RayRectangle := box_1001001.half false false

private def pw274 := cornerPower qLo qHi (7640197/33554432:ℚ) (958145012279,958145012297) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (11834501/33554432:ℚ) (1917105732560,1917105732585) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (34302843/33554432:ℚ) (10355815294955,10355815294960) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (13331323/33554432:ℚ) (2315397484398,2315397484423) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw77,pw13,![pw274,pw275,pw276,pw277]⟩

private theorem check_10010010 : CornerCheck form profiles criticalQ box_10010010 :=
  cornerCheck_leaf box_10010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10010011 : RayRectangle := box_1001001.half false true

private def pw278 := cornerPower qLo qHi (9811527/33554432:ℚ) (1424324560545,1424324560567) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (32131513/33554432:ℚ) (9336262231559,9336262231566) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (15354297/33554432:ℚ) (2896500472314,2896500472341) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw278,pw278,pw279,pw280]⟩

private theorem check_10010011 : CornerCheck form profiles criticalQ box_10010011 :=
  cornerCheck_leaf box_10010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt71 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_split box_1001001 false check_10010010 check_10010011

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half false false

private def pw281 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (7121033/33554432:ℚ) (857022687647,857022687664) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (13412489/33554432:ℚ) (2337780441766,2337780441792) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (26433399/33554432:ℚ) (6851770846823,6851770846843) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (20141943/33554432:ℚ) (4453437822612,4453437822639) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw281,pw15,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (32260291/134217728:ℚ) (1043959805088,1043959805106) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (49037507/134217728:ℚ) (2027333610976,2027333611000) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (110346045/134217728:ℚ) (7331519743136,7331519743155) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (76791613/134217728:ℚ) (4127174068304,4127174068332) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw281,pw45,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap26Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-3/16:ℚ) pw290.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010000 : CornerCheck form profiles criticalQ box_1001010000 :=
  cornerCheck_leaf box_1001010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt69 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1001010001 : RayRectangle := box_100101000.half false true

private def pw291 := cornerPower qLo qHi (36602951/134217728:ℚ) (1275309266732,1275309266753) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (44991559/134217728:ℚ) (1768690476889,1768690476913) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (106003385/134217728:ℚ) (6879501297810,6879501297830) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (80837561/134217728:ℚ) (4477097140157,4477097140185) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw291,pw292,pw293,pw294]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (-3/16:ℚ) (-1/8:ℚ) pw46.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010001 : CornerCheck form profiles criticalQ box_1001010001 :=
  cornerCheck_leaf box_1001010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt27 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_split box_100101000 false check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def box_1001010010 : RayRectangle := box_100101001.half false false

private def pw295 := cornerPower qLo qHi (18018225/67108864:ℚ) (1244167413939,1244167413959) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (22212529/67108864:ℚ) (1733523476573,1733523476596) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (57479247/67108864:ℚ) (7823146214691,7823146214707) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (36507727/67108864:ℚ) (3810164201092,3810164201120) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw281,pw30,![pw295,pw296,pw297,pw298]⟩

private theorem check_1001010010 : CornerCheck form profiles criticalQ box_1001010010 :=
  cornerCheck_leaf box_1001010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt74 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1001010011 : RayRectangle := box_100101001.half false true

private def pw299 := cornerPower qLo qHi (20189555/67108864:ℚ) (1490044826275,1490044826298) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (55307917/67108864:ℚ) (7359950656612,7359950656630) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (38530701/67108864:ℚ) (4150179375955,4150179375982) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw299,pw299,pw300,pw301]⟩

private theorem check_1001010011 : CornerCheck form profiles criticalQ box_1001010011 :=
  cornerCheck_leaf box_1001010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt76 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_split box_100101001 false check_1001010010 check_1001010011

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw302 := cornerPower qLo qHi (69429743/268435456:ℚ) (1172628713953,1172628713973) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (94595567/268435456:ℚ) (1914524693185,1914524693210) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (207394321/268435456:ℚ) (6643791844933,6643791844954) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (165451281/268435456:ℚ) (4643963910531,4643963910558) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw30,pw110,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (78115063/268435456:ℚ) (1413492582960,1413492582982) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (86503671/268435456:ℚ) (1661525373522,1661525373545) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (198709001/268435456:ℚ) (6208239912197,6208239912220) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (173543177/268435456:ℚ) (5009067138416,5009067138443) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw45,pw110,![pw306,pw307,pw308,pw309]⟩

private theorem check_10010101000 : CornerCheck form profiles criticalQ box_10010101000 :=
  cornerCheck_leaf box_10010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt78 pt32 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw310 := cornerPower qLo qHi (40945611/134217728:ℚ) (1523313636216,1523313636238) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (101660725/134217728:ℚ) (6438188473161,6438188473183) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (84883509/134217728:ℚ) (4837419677142,4837419677169) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw310,pw310,pw311,pw312]⟩

private theorem check_10010101001 : CornerCheck form profiles criticalQ box_10010101001 :=
  cornerCheck_leaf box_10010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt75 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def pw313 := cornerPower qLo qHi (152453967/536870912:ℚ) (1359726738177,1359726738198) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (177619791/536870912:ℚ) (1732279876676,1732279876700) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (392805553/536870912:ℚ) (6094426774134,6094426774158) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (350862513/536870912:ℚ) (5095716681424,5095716681450) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw45,pw131,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (161139287/536870912:ℚ) (1484533928530,1484533928553) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (169527895/536870912:ℚ) (1608874899390,1608874899413) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (384120233/536870912:ℚ) (5882232520288,5882232520312) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (358954409/536870912:ℚ) (5283236881001,5283236881026) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw110,pw131,![pw317,pw318,pw319,pw320]⟩

private def gap28Cap : ℚ := pw156.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_uniform pw156 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101000 : CornerCheck form profiles criticalQ box_1001010101000 :=
  cornerCheck_leaf box_1001010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt81 pt35 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw321 := cornerPower qLo qHi (82457723/268435456:ℚ) (1540049519389,1540049519411) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (194366341/268435456:ℚ) (5994575427013,5994575427037) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (177589125/268435456:ℚ) (5195417621667,5195417621693) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw110,pw110,![pw321,pw321,pw322,pw323]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw157.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw157 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101001 : CornerCheck form profiles criticalQ box_1001010101001 :=
  cornerCheck_leaf box_1001010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt79 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def pw324 := cornerPower qLo qHi (40426447/134217728:ℚ) (1492814388807,1492814388829) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (42523599/134217728:ℚ) (1617404424280,1617404424303) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (93791281/134217728:ℚ) (5666366786764,5666366786789) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (91694129/134217728:ℚ) (5466871486876,5466871486901) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw131,pw15,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (165481947/536870912:ℚ) (1548442745730,1548442745753) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (379777573/536870912:ℚ) (5777179358627,5777179358651) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (363000357/536870912:ℚ) (5377931923989,5377931924015) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw328,pw328,pw329,pw330]⟩

private theorem check_10010101010100 : CornerCheck form profiles criticalQ box_10010101010100 :=
  cornerCheck_leaf box_10010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt82 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def pw331 := cornerPower qLo qHi (169824607/536870912:ℚ) (1613340269051,1613340269074) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (161435999/536870912:ℚ) (1488868803367,1488868803390) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (375434913/536870912:ℚ) (5672826552677,5672826552702) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (367046305/536870912:ℚ) (5473246395855,5473246395880) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw131,![pw331,pw332,pw333,pw334]⟩

private theorem check_10010101010101 : CornerCheck form profiles criticalQ box_10010101010101 :=
  cornerCheck_leaf box_10010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt85 pt38 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def pw335 := cornerPower qLo qHi (84629053/268435456:ℚ) (1604818673816,1604818673839) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (80434749/268435456:ℚ) (1480596441384,1480596441406) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (192195011/268435456:ℚ) (5888782009508,5888782009532) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (179612099/268435456:ℚ) (5289531935158,5289531935184) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw131,pw110,![pw335,pw336,pw337,pw338]⟩

private theorem check_10010101010110 : CornerCheck form profiles criticalQ box_10010101010110 :=
  cornerCheck_leaf box_10010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt83 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def pw339 := cornerPower qLo qHi (86800383/268435456:ℚ) (1670567317517,1670567317540) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (78411775/268435456:ℚ) (1422011704458,1422011704479) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (190023681/268435456:ℚ) (5783685447377,5783685447401) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (181635073/268435456:ℚ) (5384268371829,5384268371855) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw15,pw110,![pw339,pw340,pw341,pw342]⟩

private theorem check_10010101010111 : CornerCheck form profiles criticalQ box_10010101010111 :=
  cornerCheck_leaf box_10010101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt87 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_split box_1001010101011 false check_10010101010110 check_10010101010111

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw343 := cornerPower qLo qHi (43116941/134217728:ℚ) (1653319606994,1653319607017) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (38922637/134217728:ℚ) (1405762879369,1405762879391) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (99489395/134217728:ℚ) (6221604838710,6221604838733) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (86906483/134217728:ℚ) (5021414947918,5021414947945) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw110,pw45,![pw343,pw344,pw345,pw346]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt83 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw347 := cornerPower qLo qHi (22101303/67108864:ℚ) (1719785585362,1719785585385) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (18955575/67108864:ℚ) (1348303163742,1348303163763) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (49201865/67108864:ℚ) (6114341819676,6114341819699) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (43958985/67108864:ℚ) (5114360102649,5114360102675) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw131,pw45,![pw347,pw348,pw349,pw350]⟩

private theorem check_1001010101110 : CornerCheck form profiles criticalQ box_1001010101110 :=
  cornerCheck_leaf box_1001010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt89 pt87 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def pw351 := cornerPower qLo qHi (45288271/134217728:ℚ) (1787213464056,1787213464080) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (36899663/134217728:ℚ) (1291733338261,1291733338282) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (97318065/134217728:ℚ) (6007768830482,6007768830506) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (88929457/134217728:ℚ) (5207932891350,5207932891376) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw351,pw352,pw353,pw354]⟩

private theorem check_1001010101111 : CornerCheck form profiles criticalQ box_1001010101111 :=
  cornerCheck_leaf box_1001010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt90 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw355 := cornerPower qLo qHi (22360885/67108864:ℚ) (1751910126041,1751910126065) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (18166581/67108864:ℚ) (1260442914177,1260442914198) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (53136587/67108864:ℚ) (6907273064307,6907273064327) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (40553675/67108864:ℚ) (4500802692168,4500802692196) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw45,pw30,![pw355,pw356,pw357,pw358]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt77 pt80 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw359 := cornerPower qLo qHi (11723275/33554432:ℚ) (1888626754532,1888626754557) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (8577547/33554432:ℚ) (1151036669618,1151036669637) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (26025461/33554432:ℚ) (6684933220268,6684933220289) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (20782581/33554432:ℚ) (4680022082362,4680022082389) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw110,pw30,![pw359,pw360,pw361,pw362]⟩

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_leaf box_10010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt92 pt89 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def pw363 := cornerPower qLo qHi (24532215/67108864:ℚ) (2029098059564,2029098059588) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (16143607/67108864:ℚ) (1045341028472,1045341028490) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (50965257/67108864:ℚ) (6465289800078,6465289800100) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (42576649/67108864:ℚ) (4861811094099,4861811094126) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw363,pw364,pw365,pw366]⟩

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_leaf box_10010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt93 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def box_100101100 : RayRectangle := box_10010110.half true false

private def box_1001011000 : RayRectangle := box_100101100.half false false

private def pw367 := cornerPower qLo qHi (35469949/134217728:ℚ) (1213310629135,1213310629155) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (43858557/134217728:ℚ) (1698617828093,1698617828116) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (123913603/134217728:ℚ) (8810817945851,8810817945862) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (65193347/134217728:ℚ) (3183796429738,3183796429766) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw13,pw281,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (39812609/134217728:ℚ) (1457047934620,1457047934642) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (119570943/134217728:ℚ) (8326450020687,8326450020700) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (69239295/134217728:ℚ) (3502604045675,3502604045702) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw281,pw281,![pw371,pw371,pw372,pw373]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011000 : CornerCheck form profiles criticalQ box_1001011000 :=
  cornerCheck_leaf box_1001011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt95 pt76 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001011001 : RayRectangle := box_100101100.half false true

private def pw374 := cornerPower qLo qHi (44155269/134217728:ℚ) (1716867418771,1716867418795) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (35766661/134217728:ℚ) (1229436589507,1229436589527) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (115228283/134217728:ℚ) (7852265553864,7852265553880) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (73285243/134217728:ℚ) (3832502031222,3832502031250) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw30,pw281,![pw374,pw375,pw376,pw377]⟩

private theorem check_1001011001 : CornerCheck form profiles criticalQ box_1001011001 :=
  cornerCheck_leaf box_1001011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt96 pt77 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_100101100 : CornerCheck form profiles criticalQ box_100101100 :=
  cornerCheck_split box_100101100 false check_1001011000 check_1001011001

private def box_100101101 : RayRectangle := box_10010110.half true true

private def pw378 := cornerPower qLo qHi (11982857/33554432:ℚ) (1955335963082,1955335963107) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (7788553/33554432:ℚ) (987800411972,987800411991) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (29960183/33554432:ℚ) (8356246426079,8356246426092) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (17377271/33554432:ℚ) (3524259935401,3524259935429) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw378,pw379,pw380,pw381]⟩

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw290.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101101 : CornerCheck form profiles criticalQ box_100101101 :=
  cornerCheck_leaf box_100101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt72 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_split box_10010110 true check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def pw382 := cornerPower qLo qHi (48497929/134217728:ℚ) (1992091007398,1992091007423) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (31720713/134217728:ℚ) (1016420436248,1016420436267) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (110885623/134217728:ℚ) (7388422161664,7388422161682) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (77331191/134217728:ℚ) (4173231845235,4173231845263) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw45,pw281,![pw382,pw383,pw384,pw385]⟩

private theorem check_1001011100 : CornerCheck form profiles criticalQ box_1001011100 :=
  cornerCheck_leaf box_1001011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt97 pt92 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw386 := cornerPower qLo qHi (6534261/16777216:ℚ) (2243472440214,2243472440239) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3388533/16777216:ℚ) (792343667529,792343667545) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (14437259/16777216:ℚ) (7881424802181,7881424802196) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (9194379/16777216:ℚ) (3854888016765,3854888016793) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw45,pw13,![pw386,pw387,pw388,pw389]⟩

private theorem check_1001011101 : CornerCheck form profiles criticalQ box_1001011101 :=
  cornerCheck_leaf box_1001011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw390 := cornerPower qLo qHi (52840589/134217728:ℚ) (2282129274406,2282129274432) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (27674765/134217728:ℚ) (818747708445,818747708462) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (106542963/134217728:ℚ) (6935086102751,6935086102771) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (81377139/134217728:ℚ) (4524554414754,4524554414781) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw281,![pw390,pw391,pw392,pw393]⟩

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt99 pt94 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def pw394 := cornerPower qLo qHi (14154187/33554432:ℚ) (2545968883869,2545968883895) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (5765579/33554432:ℚ) (613269187432,613269187446) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (27788853/33554432:ℚ) (7416934217276,7416934217293) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (19400245/33554432:ℚ) (4196331407788,4196331407816) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw394,pw395,pw396,pw397]⟩

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_leaf box_1001011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def box_1001100 : RayRectangle := box_100110.half true false

private def pw398 := cornerPower qLo qHi (14713893/67108864:ℚ) (902457645111,902457645129) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (23102501/67108864:ℚ) (1844891189177,1844891189201) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (77560795/67108864:ℚ) (12578663255619,12578663255641) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (18840539/67108864:ℚ) (1335357296377,1335357296398) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw77,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (23399213/67108864:ℚ) (1882586846671,1882586846696) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (15010605/67108864:ℚ) (931471152472,931471152490) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (68875475/67108864:ℚ) (10420435207951,10420435207957) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (26932435/67108864:ℚ) (2352640698289,2352640698315) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw13,pw77,![pw402,pw403,pw404,pw405]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001100 : CornerCheck form profiles criticalQ box_1001100 :=
  cornerCheck_leaf box_1001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt103 pt72 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1001101 : RayRectangle := box_100110.half true true

private def pw406 := cornerPower qLo qHi (6793843/16777216:ℚ) (2386364419339,2386364419365) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (2599539/16777216:ℚ) (520547095404,520547095418) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (18371981/16777216:ℚ) (11547945523705,11547945523719) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (5789069/16777216:ℚ) (1851702122702,1851702122726) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw406,pw407,pw408,pw409]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw86.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw86 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101 : CornerCheck form profiles criticalQ box_1001101 :=
  cornerCheck_leaf box_1001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt66 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_split box_100110 true check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw410 := cornerPower qLo qHi (27741873/67108864:ℚ) (2465690007566,2465690007593) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (10964657/67108864:ℚ) (566207395469,566207395483) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (64532815/67108864:ℚ) (9398461851572,9398461851579) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (30978383/67108864:ℚ) (2936936648096,2936936648123) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw30,pw77,![pw410,pw411,pw412,pw413]⟩

private theorem check_10011100 : CornerCheck form profiles criticalQ box_10011100 :=
  cornerCheck_leaf box_10011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt104 pt98 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_10011101 : RayRectangle := box_1001110.half true true

private def pw414 := cornerPower qLo qHi (1969877/4194304:ℚ) (3018438612012,3018438612040) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (397013/4194304:ℚ) (238357015279,238357015288) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (4321579/4194304:ℚ) (10485203356530,10485203356536) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1700139/4194304:ℚ) (2390102790120,2390102790146) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw414,pw415,pw416,pw417]⟩

private theorem check_10011101 : CornerCheck form profiles criticalQ box_10011101 :=
  cornerCheck_leaf box_10011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw418 := cornerPower qLo qHi (29913203/67108864:ℚ) (2778495918934,2778495918961) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (8941683/67108864:ℚ) (409813485890,409813485902) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (62361485/67108864:ℚ) (8902206091642,8902206091652) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (33001357/67108864:ℚ) (3246671419719,3246671419747) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw45,pw77,![pw418,pw419,pw420,pw421]⟩

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt106 pt100 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw422 := cornerPower qLo qHi (32084533/67108864:ℚ) (3104878546805,3104878546833) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (6918709/67108864:ℚ) (272917012557,272917012567) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (60190155/67108864:ℚ) (8415956993155,8415956993168) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (35024331/67108864:ℚ) (3567719309038,3567719309066) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw15,pw77,![pw422,pw423,pw424,pw425]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt108 pt102 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw426 := cornerPower qLo qHi (8965173/16777216:ℚ) (3703690349203,3703690349231) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (576565/16777216:ℚ) (47842996814,47842996819) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (16200651/16777216:ℚ) (9460813768614,9460813768621) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (7812043/16777216:ℚ) (2977579349622,2977579349650) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw426,pw427,pw428,pw429]⟩

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw430 := cornerPower qLo qHi (1014003/4194304:ℚ) (1053608751356,1053608751375) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (7374605/4194304:ℚ) (24459118497142,24459118497292) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw430,pw430,pw431,pw430]⟩

private def pw432 := cornerPower qLo qHi (524917/1048576:ℚ) (3339673939880,3339673939908) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (629/1048576:ℚ) (78222416,78222419) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1572235/1048576:ℚ) (19003023909599,19003023909684) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw432,pw433,pw434,pw433]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt111 pt66 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw435 := cornerPower qLo qHi (5285001/8388608:ℚ) (4808232660355,4808232660381) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (1006455/8388608:ℚ) (347068424516,347068424527) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (11492215/8388608:ℚ) (16469723683430,16469723683488) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw435,pw436,pw437,pw436]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt112 pt105 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw438 := cornerPower qLo qHi (17363845/33554432:ℚ) (3519945203346,3519945203374) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (586629/33554432:ℚ) (16391115675,16391115679) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (41356411/33554432:ℚ) (13928470310951,13928470310985) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (7801979/33554432:ℚ) (990500618073,990500618091) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw438,pw439,pw440,pw441]⟩

private def pw442 := cornerPower qLo qHi (19535175/33554432:ℚ) (4242683760937,4242683760965) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (1436345/33554432:ℚ) (67763040568,67763040573) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (39185081/33554432:ℚ) (12787342051343,12787342051368) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (9824953/33554432:ℚ) (1427414939543,1427414939564) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw30,pw35,![pw442,pw443,pw444,pw445]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt114 pt107 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def pw446 := cornerPower qLo qHi (21706505/33554432:ℚ) (5014048272882,5014048272908) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (3459319/33554432:ℚ) (272912573594,272912573604) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (37013751/33554432:ℚ) (11682622291306,11682622291321) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (11847927/33554432:ℚ) (1920554038641,1920554038666) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw446,pw447,pw448,pw449]⟩

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_leaf box_1011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt115 pt110 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw450 := cornerPower qLo qHi (11655667/16777216:ℚ) (5614178926541,5614178926566) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (3024397/16777216:ℚ) (661697301036,661697301051) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (21898765/16777216:ℚ) (15253859044844,15253859044890) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw450,pw451,pw452,pw451]⟩

private def gap35Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt113 pt115 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw453 := cornerPower qLo qHi (2577605/4194304:ℚ) (4622425491355,4622425491382) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (305979/4194304:ℚ) (157742204472,157742204479) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (4762427/4194304:ℚ) (12230378236047,12230378236067) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (1354555/4194304:ℚ) (1667247744217,1667247744240) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw45,pw35,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (24396999/33554432:ℚ) (6034201653556,6034201653580) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (7060281/33554432:ℚ) (845463093821,845463093838) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (42711865/33554432:ℚ) (14658918159403,14658918159444) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw457,pw458,pw459,pw458]⟩

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def box_101111110 : RayRectangle := box_10111111.half true false

private def pw460 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (45017839/67108864:ℚ) (5310984587030,5310984587056) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (9508113/67108864:ℚ) (451715740185,451715740197) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (80811281/67108864:ℚ) (13424371396076,13424371396105) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (17896721/67108864:ℚ) (1230895970237,1230895970257) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw45,pw460,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower qLo qHi (47189169/67108864:ℚ) (5722683218023,5722683218047) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (11531087/67108864:ℚ) (613263202561,613263202576) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (78639951/67108864:ℚ) (12857182917401,12857182917426) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (19919695/67108864:ℚ) (1458601696317,1458601696339) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw15,pw460,![pw465,pw466,pw467,pw468]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw44.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111110 : CornerCheck form profiles criticalQ box_101111110 :=
  cornerCheck_leaf box_101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt120 pt116 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_101111111 : RayRectangle := box_10111111.half true true

private def pw469 := cornerPower qLo qHi (3185333/4194304:ℚ) (6465304075577,6465304075599) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1008971/4194304:ℚ) (1045333741716,1045333741735) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (5203275/4194304:ℚ) (14072758542872,14072758542907) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw469,pw470,pw471,pw470]⟩

private def pw472 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw472.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw472 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111111 : CornerCheck form profiles criticalQ box_101111111 :=
  cornerCheck_leaf box_101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt119 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_split box_10111111 true check_101111110 check_101111111

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 false check_10111110 check_10111111

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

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

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw473 := cornerPower qLo qHi (178509927/536870912:ℚ) (1746059512140,1746059512164) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (153344103/536870912:ℚ) (1372331327134,1372331327155) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (366749593/536870912:ℚ) (5466235467330,5466235467355) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (375138201/536870912:ℚ) (5665722297702,5665722297726) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw110,pw131,![pw473,pw474,pw475,pw476]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt86 pt53 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw477 := cornerPower qLo qHi (91143043/268435456:ℚ) (1804962444239,1804962444263) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (74365827/268435456:ℚ) (1307484517747,1307484517768) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (185681021/268435456:ℚ) (5575596118714,5575596118739) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw110,pw110,![pw477,pw478,pw479,pw479]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt88 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw480 := cornerPower qLo qHi (95485703/268435456:ℚ) (1943157085200,1943157085224) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (70319879/268435456:ℚ) (1196546057059,1196546057079) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (181338361/268435456:ℚ) (5370334446081,5370334446106) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (189726969/268435456:ℚ) (5769378314417,5769378314441) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw45,pw110,![pw480,pw481,pw482,pw483]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt124 pt54 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw484 := cornerPower qLo qHi (47459601/134217728:ℚ) (1924916685496,1924916685520) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (34876689/134217728:ℚ) (1181303939074,1181303939094) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (95146735/134217728:ℚ) (5796705730816,5796705730841) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (90952431/134217728:ℚ) (5396949526737,5396949526763) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw110,pw45,![pw484,pw485,pw486,pw487]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt91 pt124 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw488 := cornerPower qLo qHi (49630931/134217728:ℚ) (2066355907802,2066355907827) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (32853715/134217728:ℚ) (1074559988374,1074559988393) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (92975405/134217728:ℚ) (5588441633278,5588441633303) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw488,pw489,pw490,pw490]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt126 pt125 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw491 := cornerPower qLo qHi (53973591/134217728:ℚ) (2360171455664,2360171455690) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (28807767/134217728:ℚ) (872507373059,872507373076) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (88632745/134217728:ℚ) (5180419151429,5180419151455) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (97021353/134217728:ℚ) (5978762937842,5978762937866) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw491,pw492,pw493,pw494]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt127 pt55 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw495 := cornerPower qLo qHi (3202235/8388608:ℚ) (2173254130065,2173254130090) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (1891515/8388608:ℚ) (943450854628,943450854646) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (6234949/8388608:ℚ) (6248366498848,6248366498871) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (5448517/8388608:ℚ) (5046144209201,5046144209227) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw110,pw30,![pw495,pw496,pw497,pw498]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt94 pt126 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw499 := cornerPower qLo qHi (26703545/67108864:ℚ) (2321029304227,2321029304253) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (14120633/67108864:ℚ) (845469831661,845469831678) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (48793927/67108864:ℚ) (6034187737039,6034187737062) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (44599623/67108864:ℚ) (5232996753390,5232996753416) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw45,pw30,![pw499,pw500,pw501,pw502]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt129 pt127 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw503 := cornerPower qLo qHi (28874875/67108864:ℚ) (2627193082975,2627193083001) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (12097659/67108864:ℚ) (661703456186,661703456201) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (46622597/67108864:ℚ) (5614165375699,5614165375724) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw503,pw504,pw505,pw505]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt130 pt128 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw506 := cornerPower qLo qHi (33217535/67108864:ℚ) (3280444257427,3280444257454) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (8051711/67108864:ℚ) (347073275269,347073275280) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (42279937/67108864:ℚ) (4808219862784,4808219862811) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (50668545/67108864:ℚ) (6405733577601,6405733577623) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw506,pw507,pw508,pw509]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt131 pt56 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw510 := cornerPower qLo qHi (57183249/134217728:ℚ) (2586463307086,2586463307112) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (23628817/134217728:ℚ) (637316496738,637316496753) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (102200303/134217728:ℚ) (6492433119832,6492433119854) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (85423087/134217728:ℚ) (4886247758166,4886247758193) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw45,pw281,![pw510,pw511,pw512,pw513]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt101 pt130 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw514 := cornerPower qLo qHi (3809963/8388608:ℚ) (2862356764063,2862356764090) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (1188523/8388608:ℚ) (451721086434,451721086446) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (6675797/8388608:ℚ) (6962940369734,6962940369754) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (5102933/8388608:ℚ) (4548352244323,4548352244351) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw45,pw13,![pw514,pw515,pw516,pw517]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw518 := cornerPower qLo qHi (16325517/33554432:ℚ) (3192215927292,3192215927320) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (3742605/33554432:ℚ) (309173969804,309173969814) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (25617523/33554432:ℚ) (6519618386378,6519618386400) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (21423219/33554432:ℚ) (4910729609978,4910729610004) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw518,pw519,pw520,pw521]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt134 pt131 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw522 := cornerPower qLo qHi (18496847/33554432:ℚ) (3890863385489,3890863385516) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (1719631/33554432:ℚ) (90136295200,90136295206) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (23446193/33554432:ℚ) (5665743530484,5665743530509) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw522,pw523,pw524,pw524]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt135 pt132 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw525 := cornerPower qLo qHi (22839507/33554432:ℚ) (5435145141512,5435145141538) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (2326317/33554432:ℚ) (145512426915,145512426922) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (19103533/33554432:ℚ) (4095064992298,4095064992325) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (27492141/33554432:ℚ) (7291808235942,7291808235960) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw525,pw526,pw527,pw528]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt136 pt57 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw529 := cornerPower qLo qHi (34255863/67108864:ℚ) (3444448275094,3444448275121) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (4895735/67108864:ℚ) (157745830369,157745830377) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (58018825/67108864:ℚ) (7939862871502,7939862871518) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (37047305/67108864:ℚ) (3899804160927,3899804160955) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw45,pw77,![pw529,pw530,pw531,pw532]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt109 pt134 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw533 := cornerPower qLo qHi (36427193/67108864:ℚ) (3796851175153,3796851175181) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (2872761/67108864:ℚ) (67765695080,67765695085) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (55847495/67108864:ℚ) (7474079816803,7474079816821) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (39070279/67108864:ℚ) (4242671540958,4242671540986) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw30,pw77,![pw533,pw534,pw535,pw536]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt138 pt135 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw537 := cornerPower qLo qHi (5025419/8388608:ℚ) (4439334929552,4439334929579) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (217461/8388608:ℚ) (30602751945,30602751949) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (7557493/8388608:ℚ) (8475824325014,8475824325027) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (4411765/8388608:ℚ) (3611374949879,3611374949907) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw537,pw538,pw539,pw540]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt110 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw541 := cornerPower qLo qHi (11136503/16777216:ℚ) (5223030327607,5223030327633) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (1446409/16777216:ℚ) (205551333340,205551333349) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (14029321/16777216:ℚ) (7531387129849,7531387129866) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (9835017/16777216:ℚ) (4289199235281,4289199235309) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw541,pw542,pw543,pw544]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt140 pt136 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw545 := cornerPower qLo qHi (13307833/16777216:ℚ) (6926803621519,6926803621540) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (3469383/16777216:ℚ) (822516165240,822516165257) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (11857991/16777216:ℚ) (5769421065109,5769421065134) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw545,pw546,pw547,pw547]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt141 pt137 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw548 := cornerPower qLo qHi (31524827/33554432:ℚ) (9058410263787,9058410263796) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (10418213/33554432:ℚ) (1566418281360,1566418281383) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (35584037/33554432:ℚ) (10975516944003,10975516944013) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw548,pw549,pw549,pw550]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt137 pt58 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw551 := cornerPower qLo qHi (17650493/16777216:ℚ) (10837465561184,10837465561193) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (7515331/16777216:ℚ) (2800333803513,2800333803540) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (15903939/16777216:ℚ) (9187657288265,9187657288273) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw551,pw552,pw552,pw553]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt142 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw554 := cornerPower qLo qHi (23877835/33554432:ℚ) (5831952166190,5831952166214) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (5482293/33554432:ℚ) (566201584387,566201584401) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (34842421/33554432:ℚ) (10615183400456,10615183400464) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (13870901/33554432:ℚ) (2465680005731,2465680005757) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw30,pw35,![pw554,pw555,pw556,pw557]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt116 pt140 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw558 := cornerPower qLo qHi (26049165/33554432:ℚ) (6694586056425,6694586056446) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (7505267/33554432:ℚ) (931464169377,931464169395) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (32671091/33554432:ℚ) (9585973441424,9585973441429) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (15893875/33554432:ℚ) (3059481371154,3059481371182) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw558,pw559,pw560,pw561]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt145 pt141 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def box_111001000 : RayRectangle := box_11100100.half true false

private def pw562 := cornerPower qLo qHi (11396085/16777216:ℚ) (5417301613751,5417301613776) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (2235403/16777216:ℚ) (409808328342,409808328354) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (17964043/16777216:ℚ) (11144185385367,11144185385378) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (6429707/16777216:ℚ) (2186843021051,2186843021076) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw45,pw35,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (49360499/67108864:ℚ) (6145616478542,6145616478565) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (13554061/67108864:ℚ) (792337089155,792337089171) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (76468621/67108864:ℚ) (12299082562743,12299082562763) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (21942669/67108864:ℚ) (1700262066051,1700262066074) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw45,pw460,![pw566,pw567,pw568,pw569]⟩

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_leaf box_111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt121 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half true true

private def pw570 := cornerPower qLo qHi (26568329/33554432:ℚ) (6907287692493,6907287692513) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (9083255/33554432:ℚ) (1260435106411,1260435106431) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (40540535/33554432:ℚ) (13495474549526,13495474549557) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw570,pw571,pw572,pw571]⟩

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_leaf box_111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt122 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 true check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half false true

private def box_111001010 : RayRectangle := box_11100101.half true false

private def pw573 := cornerPower qLo qHi (51531829/67108864:ℚ) (6579576455438,6579576455459) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (15577035/67108864:ℚ) (987793275901,987793275919) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (74297291/67108864:ℚ) (11750176579094,11750176579110) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (23965643/67108864:ℚ) (1955326781702,1955326781727) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw30,pw460,![pw573,pw574,pw575,pw576]⟩

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_leaf box_111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt148 pt145 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half true true

private def pw577 := cornerPower qLo qHi (13826997/16777216:ℚ) (7359965631552,7359965631570) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (5047371/16777216:ℚ) (1490036521087,1490036521109) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (19727435/16777216:ℚ) (12927164082628,12927164082654) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw577,pw578,pw579,pw578]⟩

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_leaf box_111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 true check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw580 := cornerPower qLo qHi (7456331/8388608:ℚ) (8296708568276,8296708568289) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (3029429/8388608:ℚ) (1990329266217,1990329266242) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (9320885/8388608:ℚ) (11817874513104,11817874513121) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw580,pw581,pw582,pw581]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt151 pt146 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw583 := cornerPower qLo qHi (30391825/33554432:ℚ) (8547862549670,8547862549682) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (11551215/33554432:ℚ) (1844882202716,1844882202740) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (28328431/33554432:ℚ) (7646485606172,7646485606189) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (19939823/33554432:ℚ) (4382815172829,4382815172857) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw583,pw584,pw585,pw586]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt146 pt142 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw587 := cornerPower qLo qHi (2135499/2097152:ℚ) (10291360806508,10291360806513) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (1010229/2097152:ℚ) (3142200708395,3142200708422) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (2058805/2097152:ℚ) (9711739160654,9711739160659) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw587,pw588,pw589,pw588]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt152 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw590 := cornerPower qLo qHi (39077145/33554432:ℚ) (12731559974080,12731559974104) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (19643111/33554432:ℚ) (4279898021555,4279898021582) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (28031719/33554432:ℚ) (7519936513829,7519936513846) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw590,pw591,pw591,pw592]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt153 pt144 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw593 := cornerPower qLo qHi (5356663/4194304:ℚ) (14735930760243,14735930760285) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (3031945/4194304:ℚ) (5978849571725,5978849571749) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw593,pw594,pw594,pw594]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt154 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)], ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)], ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)], ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)], ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)], ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)], ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)], ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]]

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

end HlawkaCompactBox11Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)], ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)], ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)], ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)], ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)], ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)], ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)], ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaCompactBox11Chart0.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox11Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

