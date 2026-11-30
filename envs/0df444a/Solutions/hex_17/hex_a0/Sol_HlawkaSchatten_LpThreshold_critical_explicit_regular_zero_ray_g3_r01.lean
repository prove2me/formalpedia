-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g3_r01
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:52:42.289715+00:00
-- url     : https://prove2.me/submissions/312d6625-9f7c-4f48-af11-a582a0f1e254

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox11Ray1R01

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩,
  ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)]⟩,
  ⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)]⟩,
  ⟨![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)]⟩,
  ⟨![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)]⟩,
  ⟨![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_01 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half true false

private def box_0100000 : RayRectangle := box_010000.half false false

private theorem check_0100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_omitted (r:=box_0100000) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100001 : RayRectangle := box_010000.half false true

private theorem check_0100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_omitted (r:=box_0100001) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 false check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half true true

private theorem check_010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_omitted (r:=box_010001) (main:=1) ![⟨(6338358327432,6338358327455),
    (10000000000000,10000000000000),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 true check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_omitted (r:=box_010010) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010011 : RayRectangle := box_01001.half false true

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_omitted (r:=box_010011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (4173339/16777216:ℚ) (1102321379350,1102321379369) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (20992485/16777216:ℚ) (14265484272377,14265484272414) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (12561947/16777216:ℚ) (6321628257862,6321628257884) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw2]⟩

private def pw5 := cornerPower qLo qHi (20451065/33554432:ℚ) (4562251608491,4562251608518) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (46657799/33554432:ℚ) (16862656205236,16862656205298) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw5,pw6,pw5,pw5]⟩

private def pw7 := cornerPower qLo qHi (15338299/33554432:ℚ) (2891718622155,2891718622182) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34993349/33554432:ℚ) (10688155617118,10688155617126) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1438917/33554432:ℚ) (67955461101,67955461106) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (3564047/4194304:ℚ) (7725329780805,7725329780821) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (4824561/4194304:ℚ) (12484247996383,12484247996404) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1466895/4194304:ℚ) (1891662351433,1891662351458) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw1,pw0,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(2466677/8388608:ℚ), (8691063/16777216:ℚ), (-5855159/8388608:ℚ)]

private def mixed_0101 : ℚ := (-534845/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def box_011000000 : RayRectangle := box_01100000.half false false

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_omitted (r:=box_011000000) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000001 : RayRectangle := box_01100000.half false true

private def box_0110000010 : RayRectangle := box_011000001.half true false

private def box_01100000100 : RayRectangle := box_0110000010.half false false

private def box_011000001000 : RayRectangle := box_01100000100.half true false

private def box_0110000010000 : RayRectangle := box_011000001000.half false false

private theorem check_0110000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010000 :=
  adaptiveCornerCheck_omitted (r:=box_0110000010000) (main:=1) ![⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(4842040359606,4842040359633),
    (7816141442623,7816141442661),
    (7484547983565,7484547983607)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000010001 : RayRectangle := box_011000001000.half false true

private def box_01100000100010 : RayRectangle := box_0110000010001.half true false

private def box_011000001000100 : RayRectangle := box_01100000100010.half true false

private def pw19 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17827/4194304:ℚ) (1742336492,1742336495) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (4176477/4194304:ℚ) (9932718322197,9932718322201) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1459619/4194304:ℚ) (1876812389805,1876812389829) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2734685/4194304:ℚ) (5076788847945,5076788847972) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw20,![pw21,pw22,pw23,pw24]⟩

private def pw25 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (180695/33554432:ℚ) (2535310323,2535310326) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (33504809/33554432:ℚ) (9976570437162,9976570437165) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (11583959/33554432:ℚ) (1853177872887,1853177872911) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (21839401/33554432:ℚ) (5062790553280,5062790553306) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw25,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (200039/16777216:ℚ) (8936302433,8936302437) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (16577177/16777216:ℚ) (9811681026407,9811681026412) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (5442919/16777216:ℚ) (1679309767173,1679309767197) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (11334297/16777216:ℚ) (5370822193816,5370822193842) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw30,pw20,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (112637/8388608:ℚ) (10787882577,10787882580) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (8308739/8388608:ℚ) (9849514503269,9849514503273) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (2701309/8388608:ℚ) (1659644889349,1659644889372) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (5654531/8388608:ℚ) (5351881952851,5351881952876) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw30,pw25,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-11/32:ℚ) (-5/16:ℚ) pw40.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-11/32:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_011000001000100 : Fin 3 → ℚ := ![(133413/262144:ℚ), (6901259/8388608:ℚ), (-27211/16384:ℚ)]

private def mixed_011000001000100 : ℚ := (-12391/2048:ℚ)

private def form_011000001000100 : CornerBilinear := cornerBilinearOf 1 shift_011000001000100 mixed_011000001000100

private theorem check_011000001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000001000100) (cross:=mixed_011000001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000001000100) (ps:=profiles) box_011000001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw44,pw45] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_011000001000101 : RayRectangle := box_01100000100010.half true true

private def box_0110000010001010 : RayRectangle := box_011000001000101.half false false

private theorem check_0110000010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010001010 :=
  adaptiveCornerCheck_omitted (r:=box_0110000010001010) (main:=1) ![⟨(1774751145532,1774751145556),
    (5354505562457,5354505562521),
    (5210760961746,5210760961811)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(5153559756115,5153559756141),
    (7897486940017,7897486940054),
    (7761575861093,7761575861132)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000010001011 : RayRectangle := box_011000001000101.half false true

private def pw46 := cornerPower qLo qHi (21/64:ℚ) (1709780940572,1709780940595) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (76689/8388608:ℚ) (5865835652,5865835655) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (8344687/8388608:ℚ) (9917141846287,9917141846291) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2796433/8388608:ℚ) (1753223978295,1753223978318) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (5559407/8388608:ℚ) (5209887339026,5209887339052) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw46,pw25,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (353731/33554432:ℚ) (7352033187,7352033191) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33462845/33554432:ℚ) (9956772914608,9956772914611) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (11101635/33554432:ℚ) (1732378327987,1732378328010) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (22190653/33554432:ℚ) (5192454939721,5192454939747) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw46,pw51,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (502555/33554432:ℚ) (12827169832,12827169836) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33314021/33554432:ℚ) (9886678718137,9886678718140) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (10726171/33554432:ℚ) (1640438188245,1640438188268) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (22566117/33554432:ℚ) (5332390757370,5332390757396) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw30,pw51,![pw56,pw57,pw58,pw59]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-21/64:ℚ) (-5/16:ℚ) pw40.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-21/64:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw60.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0110000010001011 : Fin 3 → ℚ := ![(15423/32768:ℚ), (13603475/16777216:ℚ), (-87111/65536:ℚ)]

private def mixed_0110000010001011 : ℚ := (-629/128:ℚ)

private def form_0110000010001011 : CornerBilinear := cornerBilinearOf 1 shift_0110000010001011 mixed_0110000010001011

private theorem check_0110000010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000010001011) (cross:=mixed_0110000010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000010001011) (ps:=profiles) box_0110000010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt7 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw61,pw45] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_011000001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001000101 :=
  adaptiveCornerCheck_split box_011000001000101 false check_0110000010001010 check_0110000010001011

private theorem check_01100000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000100010 :=
  adaptiveCornerCheck_split box_01100000100010 true check_011000001000100 check_011000001000101

private def box_01100000100011 : RayRectangle := box_0110000010001.half true true

private def box_011000001000110 : RayRectangle := box_01100000100011.half false false

private theorem check_011000001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001000110 :=
  adaptiveCornerCheck_omitted (r:=box_011000001000110) (main:=1) ![⟨(1774751145532,1774751145556),
    (5354505562457,5354505562521),
    (5210760961746,5210760961811)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(5081035377300,5081035377326),
    (7870438077136,7870438077173),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000001000111 : RayRectangle := box_01100000100011.half false true

private def box_0110000010001110 : RayRectangle := box_011000001000111.half true false

private def box_01100000100011100 : RayRectangle := box_0110000010001110.half false false

private theorem check_01100000100011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000100011100 :=
  adaptiveCornerCheck_omitted (r:=box_01100000100011100) (main:=1) ![⟨(1677632282474,1677632282497),
    (5210760961746,5210760961811),
    (5137824490438,5137824490504)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(5250847699222,5250847699248),
    (7924470231221,7924470231258),
    (7843323096102,7843323096140)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100000100011101 : RayRectangle := box_0110000010001110.half false true

private def pw62 := cornerPower qLo qHi (41/128:ℚ) (1645709407092,1645709407115) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (426293/33554432:ℚ) (9882003902,9882003905) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (33390283/33554432:ℚ) (9922574311637,9922574311640) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (10912053/33554432:ℚ) (1685723981754,1685723981777) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (22380235/33554432:ℚ) (5262940688220,5262940688246) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw62,pw51,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (119375/8388608:ℚ) (11828467348,11828467352) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8367537/8388608:ℚ) (9960217236663,9960217236667) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2708047/8388608:ℚ) (1666210989766,1666210989789) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (5582257/8388608:ℚ) (5243867586102,5243867586127) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw62,pw67,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (555999/33554432:ℚ) (15055511067,15055511070) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (33391649/33554432:ℚ) (9923217708808,9923217708812) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (10648543/33554432:ℚ) (1621660965995,1621660966018) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (22512673/33554432:ℚ) (5312388360356,5312388360381) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw30,pw67,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-41/128:ℚ) (-5/16:ℚ) pw40.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-41/128:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw76.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000100011101 : Fin 3 → ℚ := ![(14821/32768:ℚ), (13510029/16777216:ℚ), (-19347/16384:ℚ)]

private def mixed_01100000100011101 : ℚ := (-2237/512:ℚ)

private def form_01100000100011101 : CornerBilinear := cornerBilinearOf 1 shift_01100000100011101 mixed_01100000100011101

private theorem check_01100000100011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000100011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000100011101) (cross:=mixed_01100000100011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000100011101) (ps:=profiles) box_01100000100011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw61,pw45] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0110000010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010001110 :=
  adaptiveCornerCheck_split box_0110000010001110 false check_01100000100011100 check_01100000100011101

private def box_0110000010001111 : RayRectangle := box_011000001000111.half true true

private theorem check_0110000010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010001111 :=
  adaptiveCornerCheck_omitted (r:=box_0110000010001111) (main:=1) ![⟨(1645709407092,1645709407115),
    (5210760961746,5210760961811),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(5250847699222,5250847699248),
    (7951388489560,7951388489596),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001000111 :=
  adaptiveCornerCheck_split box_011000001000111 true check_0110000010001110 check_0110000010001111

private theorem check_01100000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000100011 :=
  adaptiveCornerCheck_split box_01100000100011 false check_011000001000110 check_011000001000111

private theorem check_0110000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010001 :=
  adaptiveCornerCheck_split box_0110000010001 true check_01100000100010 check_01100000100011

private theorem check_011000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001000 :=
  adaptiveCornerCheck_split box_011000001000 false check_0110000010000 check_0110000010001

private def box_011000001001 : RayRectangle := box_01100000100.half true true

private theorem check_011000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001001) (main:=1) ![⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(4842040359606,4842040359633),
    (7924470231221,7924470231258),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000100 :=
  adaptiveCornerCheck_split box_01100000100 true check_011000001000 check_011000001001

private def box_01100000101 : RayRectangle := box_0110000010.half false true

private def box_011000001010 : RayRectangle := box_01100000101.half true false

private def box_0110000010100 : RayRectangle := box_011000001010.half false false

private def box_01100000101000 : RayRectangle := box_0110000010100.half true false

private def pw77 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (720671/33554432:ℚ) (22712356136,22712356139) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32833761/33554432:ℚ) (9661731807244,9661731807250) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (10157855/33554432:ℚ) (1504828703444,1504828703466) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (23396577/33554432:ℚ) (5646752157957,5646752157982) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw77,pw20,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (13111/524288:ℚ) (28906434241,28906434245) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (515273/524288:ℚ) (9728843567134,9728843567138) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (156471/524288:ℚ) (1471224802966,1471224802988) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (363721/524288:ℚ) (5601515114916,5601515114941) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw77,pw51,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw86.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw25.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw25 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_01100000101000 : Fin 3 → ℚ := ![(203695/524288:ℚ), (1646401/2097152:ℚ), (-130965/131072:ℚ)]

private def mixed_01100000101000 : ℚ := (-3989/1024:ℚ)

private def form_01100000101000 : CornerBilinear := cornerBilinearOf 1 shift_01100000101000 mixed_01100000101000

private theorem check_01100000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000101000) (cross:=mixed_01100000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000101000) (ps:=profiles) box_01100000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw61,pw87] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01100000101001 : RayRectangle := box_0110000010100.half true true

private def pw88 := cornerPower qLo qHi (610791/33554432:ℚ) (17473965837,17473965841) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33467929/33554432:ℚ) (9959170640713,9959170640716) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (10572263/33554432:ℚ) (1603287640436,1603287640459) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (22457881/33554432:ℚ) (5291910266394,5291910266420) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw39,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (480841/16777216:ℚ) (35879731140,35879731145) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16558519/16777216:ℚ) (9794183610558,9794183610562) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (4937289/16777216:ℚ) (1438858994366,1438858994388) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (11577783/16777216:ℚ) (5554836409549,5554836409574) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw77,pw39,![pw92,pw93,pw94,pw95]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw76.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000101001 : Fin 3 → ℚ := ![(202081/524288:ℚ), (13160827/16777216:ℚ), (-15073/16384:ℚ)]

private def mixed_01100000101001 : ℚ := (-7171/2048:ℚ)

private def form_01100000101001 : CornerBilinear := cornerBilinearOf 1 shift_01100000101001 mixed_01100000101001

private theorem check_01100000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000101001) (cross:=mixed_01100000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000101001) (ps:=profiles) box_01100000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw61,pw87] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0110000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010100 :=
  adaptiveCornerCheck_split box_0110000010100 true check_01100000101000 check_01100000101001

private def box_0110000010101 : RayRectangle := box_011000001010.half false true

private def pw96 := cornerPower qLo qHi (1090899/33554432:ℚ) (43815797533,43815797537) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32463533/33554432:ℚ) (9489629897253,9489629897259) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (9479507/33554432:ℚ) (1348690889632,1348690889653) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (24074925/33554432:ℚ) (5908432291927,5908432291951) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw13,pw20,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (1350781/33554432:ℚ) (61477454143,61477454148) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (32727939/33554432:ℚ) (9612423563305,9612423563311) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (9215101/33554432:ℚ) (1289555761328,1289555761349) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (23815043/33554432:ℚ) (5807663256005,5807663256029) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw39,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw104.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw51.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_0110000010101 : Fin 3 → ℚ := ![(38515/131072:ℚ), (12724493/16777216:ℚ), (-74353/131072:ℚ)]

private def mixed_0110000010101 : ℚ := (-18871/8192:ℚ)

private def form_0110000010101 : CornerBilinear := cornerBilinearOf 1 shift_0110000010101 mixed_0110000010101

private theorem check_0110000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000010101) (cross:=mixed_0110000010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000010101) (ps:=profiles) box_0110000010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw87] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_011000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001010 :=
  adaptiveCornerCheck_split box_011000001010 false check_0110000010100 check_0110000010101

private def box_011000001011 : RayRectangle := box_01100000101.half true true

private def box_0110000010110 : RayRectangle := box_011000001011.half false false

private def box_01100000101100 : RayRectangle := box_0110000010110.half false false

private def box_011000001011000 : RayRectangle := box_01100000101100.half true false

private def box_0110000010110000 : RayRectangle := box_011000001011000.half false false

private theorem check_0110000010110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010110000 :=
  adaptiveCornerCheck_omitted (r:=box_0110000010110000) (main:=1) ![⟨(1551306964695,1551306964718),
    (5064145854069,5064145854135),
    (4989698655708,4989698655774)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(5324253436601,5324253436627),
    (7978242246333,7978242246368),
    (7870438077136,7870438077173)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000010110001 : RayRectangle := box_011000001011000.half false true

private def pw106 := cornerPower qLo qHi (39/128:ℚ) (1520298809160,1520298809182) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (694435/33554432:ℚ) (21415867111,21415867115) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (33384285/33554432:ℚ) (9919749386817,9919749386820) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (10393763/33554432:ℚ) (1560595720157,1560595720179) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (22636381/33554432:ℚ) (5358730537995,5358730538020) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw106,pw39,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (811343/33554432:ℚ) (27405401143,27405401147) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (33529521/33554432:ℚ) (9988235704109,9988235704112) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (10248527/33554432:ℚ) (1526174296179,1526174296202) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (22519473/33554432:ℚ) (5314931844425,5314931844450) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw106,pw111,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (19/64:ℚ) (1458978784957,1458978784979) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (48807/2097152:ℚ) (25794195472,25794195476) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (2081113/2097152:ℚ) (9879053646761,9879053646765) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (638631/2097152:ℚ) (1518997999055,1518997999077) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1425753/2097152:ℚ) (5424791923419,5424791923444) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw116,pw39,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (901169/33554432:ℚ) (32367803380,32367803384) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (33439695/33554432:ℚ) (9945857560383,9945857560386) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (10076209/33554432:ℚ) (1485703078147,1485703078169) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (22691791/33554432:ℚ) (5379535780395,5379535780421) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw116,pw111,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-39/128:ℚ) (-19/64:ℚ) pw125.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-39/128:ℚ):ℝ) ((-19/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(19/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw126.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000010110001 : Fin 3 → ℚ := ![(51293/131072:ℚ), (412663/524288:ℚ), (-116447/131072:ℚ)]

private def mixed_0110000010110001 : ℚ := (-3349/1024:ℚ)

private def form_0110000010110001 : CornerBilinear := cornerBilinearOf 1 shift_0110000010110001 mixed_0110000010110001

private theorem check_0110000010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000010110001) (cross:=mixed_0110000010110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000010110001) (ps:=profiles) box_0110000010110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw40,pw45] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_011000001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001011000 :=
  adaptiveCornerCheck_split box_011000001011000 false check_0110000010110000 check_0110000010110001

private def box_011000001011001 : RayRectangle := box_01100000101100.half true true

private theorem check_011000001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001011001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001011001) (main:=1) ![⟨(1520298809160,1520298809182),
    (5064145854069,5064145854135),
    (4914454854596,4914454854663)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(5275274479464,5275274479489),
    (7978242246333,7978242246368),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101100 :=
  adaptiveCornerCheck_split box_01100000101100 true check_011000001011000 check_011000001011001

private def box_01100000101101 : RayRectangle := box_0110000010110.half false true

private def box_011000001011010 : RayRectangle := box_01100000101101.half true false

private def pw127 := cornerPower qLo qHi (1088031/33554432:ℚ) (43633361710,43633361715) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (33252833/33554432:ℚ) (9857913002029,9857913002033) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9738783/33554432:ℚ) (1407623472312,1407623472334) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (23029217/33554432:ℚ) (5506872730344,5506872730369) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw77,pw111,![pw127,pw128,pw129,pw130]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-19/64:ℚ) (-9/32:ℚ) pw86.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-19/64:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000001011010 : Fin 3 → ℚ := ![(46779/131072:ℚ), (3258421/4194304:ℚ), (-104933/131072:ℚ)]

private def mixed_011000001011010 : ℚ := (-1523/512:ℚ)

private def form_011000001011010 : CornerBilinear := cornerBilinearOf 1 shift_011000001011010 mixed_011000001011010

private theorem check_011000001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000001011010) (cross:=mixed_011000001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000001011010) (ps:=profiles) box_011000001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt17 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw87] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_011000001011011 : RayRectangle := box_01100000101101.half true true

private def box_0110000010110110 : RayRectangle := box_011000001011011.half false false

private def box_01100000101101100 : RayRectangle := box_0110000010110110.half true false

private def pw131 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (481397/16777216:ℚ) (35945510297,35945510301) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (16754571/16777216:ℚ) (9978615460336,9978615460339) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (5003381/16777216:ℚ) (1469506243427,1469506243449) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (11315083/16777216:ℚ) (5356398797738,5356398797763) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw116,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (37/128:ℚ) (1398595553510,1398595553531) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (993441/33554432:ℚ) (37775823428,37775823432) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (33347423/33554432:ℚ) (9902394722891,9902394722895) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (9906337/33554432:ℚ) (1446200644170,1446200644192) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (22861663/33554432:ℚ) (5443504211404,5443504211429) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw136,pw111,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (528269/16777216:ℚ) (41648624092,41648624097) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16707699/16777216:ℚ) (9934406142587,9934406142590) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (4919181/16777216:ℚ) (1430503872135,1430503872157) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (11399283/16777216:ℚ) (5419711299614,5419711299640) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw136,pw131,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (128/37:ℚ) (16738195433696,16738195433920) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-19/64:ℚ) (-37/128:ℚ) pw145.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-19/64:ℚ):ℝ) ((-37/128:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(37/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw146.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000101101100 : Fin 3 → ℚ := ![(2977/8192:ℚ), (13075077/16777216:ℚ), (-52025/65536:ℚ)]

private def mixed_01100000101101100 : ℚ := (-23/8:ℚ)

private def form_01100000101101100 : CornerBilinear := cornerBilinearOf 1 shift_01100000101101100 mixed_01100000101101100

private theorem check_01100000101101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000101101100) (cross:=mixed_01100000101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000101101100) (ps:=profiles) box_01100000101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw45] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01100000101101101 : RayRectangle := box_0110000010110110.half true true

private theorem check_01100000101101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101101101 :=
  adaptiveCornerCheck_omitted (r:=box_01100000101101101) (main:=1) ![⟨(1428669427609,1428669427630),
    (4914454854596,4914454854663),
    (4838384617552,4838384617619)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(5398034607442,5398034607468),
    (8005032025472,8005032025507),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110000010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010110110 :=
  adaptiveCornerCheck_split box_0110000010110110 true check_01100000101101100 check_01100000101101101

private def box_0110000010110111 : RayRectangle := box_011000001011011.half false true

private def pw147 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (280129/8388608:ℚ) (45716125037,45716125041) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (8370623/8388608:ℚ) (9966040050757,9966040050760) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2442817/8388608:ℚ) (1415072626679,1415072626701) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (5683647/8388608:ℚ) (5395625474309,5395625474335) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw136,pw147,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (1217837/33554432:ℚ) (52167407251,52167407256) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33385171/33554432:ℚ) (9920166654457,9920166654460) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (9606445/33554432:ℚ) (1377427252958,1377427252979) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (22899411/33554432:ℚ) (5457756785842,5457756785867) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw77,pw147,![pw152,pw153,pw154,pw155]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-37/128:ℚ) (-9/32:ℚ) pw86.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-37/128:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw146.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000010110111 : Fin 3 → ℚ := ![(44675/131072:ℚ), (12968311/16777216:ℚ), (-48525/65536:ℚ)]

private def mixed_0110000010110111 : ℚ := (-2731/1024:ℚ)

private def form_0110000010110111 : CornerBilinear := cornerBilinearOf 1 shift_0110000010110111 mixed_0110000010110111

private theorem check_0110000010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000010110111) (cross:=mixed_0110000010110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000010110111) (ps:=profiles) box_0110000010110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt24 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw45] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_011000001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001011011 :=
  adaptiveCornerCheck_split box_011000001011011 false check_0110000010110110 check_0110000010110111

private theorem check_01100000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101101 :=
  adaptiveCornerCheck_split box_01100000101101 true check_011000001011010 check_011000001011011

private theorem check_0110000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010110 :=
  adaptiveCornerCheck_split box_0110000010110 false check_01100000101100 check_01100000101101

private def box_0110000010111 : RayRectangle := box_011000001011.half false true

private def pw156 := cornerPower qLo qHi (813471/16777216:ℚ) (82558243077,82558243083) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (16488033/16777216:ℚ) (9728186147369,9728186147374) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4483487/16777216:ℚ) (1234956558710,1234956558730) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (11769441/16777216:ℚ) (5701284834296,5701284834320) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw147,![pw156,pw157,pw158,pw159]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw126.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000010111 : Fin 3 → ℚ := ![(155195/524288:ℚ), (3187463/4194304:ℚ), (-174065/262144:ℚ)]

private def mixed_0110000010111 : ℚ := (-10003/4096:ℚ)

private def form_0110000010111 : CornerBilinear := cornerBilinearOf 1 shift_0110000010111 mixed_0110000010111

private theorem check_0110000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000010111) (cross:=mixed_0110000010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000010111) (ps:=profiles) box_0110000010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt29 pt19 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw87] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_011000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001011 :=
  adaptiveCornerCheck_split box_011000001011 false check_0110000010110 check_0110000010111

private theorem check_01100000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000101 :=
  adaptiveCornerCheck_split box_01100000101 true check_011000001010 check_011000001011

private theorem check_0110000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000010 :=
  adaptiveCornerCheck_split box_0110000010 false check_01100000100 check_01100000101

private def box_0110000011 : RayRectangle := box_011000001.half true true

private def box_01100000110 : RayRectangle := box_0110000011.half false false

private theorem check_01100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000110 :=
  adaptiveCornerCheck_omitted (r:=box_01100000110) (main:=1) ![⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(4560896427484,4560896427511),
    (7816141442623,7816141442661),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100000111 : RayRectangle := box_0110000011.half false true

private def box_011000001110 : RayRectangle := box_01100000111.half false false

private def box_0110000011100 : RayRectangle := box_011000001110.half true false

private def box_01100000111000 : RayRectangle := box_0110000011100.half false false

private theorem check_01100000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111000 :=
  adaptiveCornerCheck_omitted (r:=box_01100000111000) (main:=1) ![⟨(1520298809160,1520298809182),
    (5064145854069,5064145854135),
    (4914454854596,4914454854663)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(5129342821721,5129342821747),
    (7924470231221,7924470231258),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100000111001 : RayRectangle := box_0110000011100.half false true

private def box_011000001110010 : RayRectangle := box_01100000111001.half true false

private def box_0110000011100100 : RayRectangle := box_011000001110010.half false false

private theorem check_0110000011100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011100100 :=
  adaptiveCornerCheck_omitted (r:=box_0110000011100100) (main:=1) ![⟨(1428669427609,1428669427630),
    (4914454854596,4914454854663),
    (4838384617552,4838384617619)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(5324253436601,5324253436627),
    (7978242246333,7978242246368),
    (7870438077136,7870438077173)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000011100101 : RayRectangle := box_011000001110010.half false true

private def box_01100000111001010 : RayRectangle := box_0110000011100101.half true false

private def pw160 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1185337/33554432:ℚ) (49978151051,49978151056) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (33548743/33554432:ℚ) (9997312902055,9997312902058) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (9705017/33554432:ℚ) (1399895962351,1399895962373) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (22669767/33554432:ℚ) (5371262687583,5371262687608) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw136,pw160,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (1283951/33554432:ℚ) (56726874909,56726874914) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (33450129/33554432:ℚ) (9950776702641,9950776702644) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (9541487/33554432:ℚ) (1362694054782,1362694054804) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (22833297/33554432:ℚ) (5432803068269,5432803068294) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw77,pw160,![pw165,pw166,pw167,pw168]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw42.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000111001010 : Fin 3 → ℚ := ![(44095/131072:ℚ), (12957119/16777216:ℚ), (-23563/32768:ℚ)]

private def mixed_01100000111001010 : ℚ := (-1293/512:ℚ)

private def form_01100000111001010 : CornerBilinear := cornerBilinearOf 1 shift_01100000111001010 mixed_01100000111001010

private theorem check_01100000111001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000111001010) (cross:=mixed_01100000111001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000111001010) (ps:=profiles) box_01100000111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw45] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01100000111001011 : RayRectangle := box_0110000011100101.half true true

private theorem check_01100000111001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111001011 :=
  adaptiveCornerCheck_omitted (r:=box_01100000111001011) (main:=1) ![⟨(1368758478269,1368758478290),
    (4838384617552,4838384617619),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(5398034607442,5398034607468),
    (8005032025472,8005032025507),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110000011100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011100101 :=
  adaptiveCornerCheck_split box_0110000011100101 true check_01100000111001010 check_01100000111001011

private theorem check_011000001110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001110010 :=
  adaptiveCornerCheck_split box_011000001110010 false check_0110000011100100 check_0110000011100101

private def box_011000001110011 : RayRectangle := box_01100000111001.half true true

private theorem check_011000001110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001110011 :=
  adaptiveCornerCheck_omitted (r:=box_011000001110011) (main:=1) ![⟨(1398595553510,1398595553531),
    (4914454854596,4914454854663),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(5275274479464,5275274479489),
    (7978242246333,7978242246368),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111001 :=
  adaptiveCornerCheck_split box_01100000111001 true check_011000001110010 check_011000001110011

private theorem check_0110000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011100 :=
  adaptiveCornerCheck_split box_0110000011100 false check_01100000111000 check_01100000111001

private def box_0110000011101 : RayRectangle := box_011000001110.half true true

private theorem check_0110000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011101 :=
  adaptiveCornerCheck_omitted (r:=box_0110000011101) (main:=1) ![⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(5032896847427,5032896847453),
    (7924470231221,7924470231258),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001110 :=
  adaptiveCornerCheck_split box_011000001110 true check_0110000011100 check_0110000011101

private def box_011000001111 : RayRectangle := box_01100000111.half false true

private def box_0110000011110 : RayRectangle := box_011000001111.half true false

private def box_01100000111100 : RayRectangle := box_0110000011110.half false false

private def box_011000001111000 : RayRectangle := box_01100000111100.half true false

private def pw169 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (84427/2097152:ℚ) (61481133101,61481133107) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2094645/2097152:ℚ) (9981059496591,9981059496594) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (592331/2097152:ℚ) (1348192344159,1348192344180) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1422901/2097152:ℚ) (5407602826170,5407602826196) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw77,pw169,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (17/64:ℚ) (1223172958066,1223172958086) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1418587/33554432:ℚ) (66440006033,66440006039) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (33184421/33554432:ℚ) (9825787780788,9825787780792) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (9282907/33554432:ℚ) (1304627378180,1304627378201) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (23222949/33554432:ℚ) (5580478565625,5580478565650) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw174,pw147,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1556313/33554432:ℚ) (76950259884,76950259889) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (33308839/33554432:ℚ) (9884241356299,9884241356303) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (9158489/33554432:ℚ) (1277021873724,1277021873744) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (23085223/33554432:ℚ) (5528114373837,5528114373862) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw174,pw169,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-17/64:ℚ) pw183.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-17/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw42.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000001111000 : Fin 3 → ℚ := ![(40159/131072:ℚ), (12818491/16777216:ℚ), (-87081/131072:ℚ)]

private def mixed_011000001111000 : ℚ := (-4731/2048:ℚ)

private def form_011000001111000 : CornerBilinear := cornerBilinearOf 1 shift_011000001111000 mixed_011000001111000

private theorem check_011000001111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000001111000) (cross:=mixed_011000001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000001111000) (ps:=profiles) box_011000001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw40,pw87] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_011000001111001 : RayRectangle := box_01100000111100.half true true

private def box_0110000011110010 : RayRectangle := box_011000001111001.half false false

private theorem check_0110000011110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011110010 :=
  adaptiveCornerCheck_omitted (r:=box_0110000011110010) (main:=1) ![⟨(1309800114653,1309800114674),
    (4761456152524,4761456152591),
    (4683635521618,4683635521686)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(5422711526804,5422711526829),
    (8031758343689,8031758343724),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110000011110011 : RayRectangle := box_011000001111001.half false true

private def pw184 := cornerPower qLo qHi (35/128:ℚ) (1280681587941,1280681587962) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (726319/16777216:ℚ) (68985376017,68985376022) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (16706257/16777216:ℚ) (9933047207985,9933047207988) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4658479/16777216:ℚ) (1312220437683,1312220437704) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (11463377/16777216:ℚ) (5468089315021,5468089315046) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw184,pw169,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1590861/33554432:ℚ) (79675201062,79675201068) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33536435/33554432:ℚ) (9991500349324,9991500349327) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (9193037/33554432:ℚ) (1284665422792,1284665422813) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (22788531/33554432:ℚ) (5415930801092,5415930801118) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw184,pw189,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (212089/4194304:ℚ) (88239677966,88239677971) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4178823/4194304:ℚ) (9941562884887,9941562884890) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1129593/4194304:ℚ) (1250220955288,1250220955308) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2868103/4194304:ℚ) (5474921667524,5474921667549) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw174,pw189,![pw194,pw195,pw196,pw197]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-35/128:ℚ) (-17/64:ℚ) pw183.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-35/128:ℚ):ℝ) ((-17/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw198 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw198.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw198 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000011110011 : Fin 3 → ℚ := ![(38277/131072:ℚ), (3191967/4194304:ℚ), (-83311/131072:ℚ)]

private def mixed_0110000011110011 : ℚ := (-17/8:ℚ)

private def form_0110000011110011 : CornerBilinear := cornerBilinearOf 1 shift_0110000011110011 mixed_0110000011110011

private theorem check_0110000011110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000011110011) (cross:=mixed_0110000011110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000011110011) (ps:=profiles) box_0110000011110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw86,pw87] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_011000001111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001111001 :=
  adaptiveCornerCheck_split box_011000001111001 false check_0110000011110010 check_0110000011110011

private theorem check_01100000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111100 :=
  adaptiveCornerCheck_split box_01100000111100 true check_011000001111000 check_011000001111001

private def box_01100000111101 : RayRectangle := box_0110000011110.half false true

private def pw199 := cornerPower qLo qHi (956749/16777216:ℚ) (106765384391,106765384398) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16606899/16777216:ℚ) (9839578026070,9839578026074) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4364621/16777216:ℚ) (1183467009826,1183467009846) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (11626163/16777216:ℚ) (5591671427305,5591671427330) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw189,![pw199,pw200,pw201,pw202]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-17/64:ℚ) (-1/4:ℚ) pw104.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-17/64:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw42.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000111101 : Fin 3 → ℚ := ![(70651/262144:ℚ), (6329749/8388608:ℚ), (-39827/65536:ℚ)]

private def mixed_01100000111101 : ℚ := (-8431/4096:ℚ)

private def form_01100000111101 : CornerBilinear := cornerBilinearOf 1 shift_01100000111101 mixed_01100000111101

private theorem check_01100000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000111101) (cross:=mixed_01100000111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000111101) (ps:=profiles) box_01100000111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt30 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw86,pw87] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_0110000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011110 :=
  adaptiveCornerCheck_split box_0110000011110 false check_01100000111100 check_01100000111101

private def box_0110000011111 : RayRectangle := box_011000001111.half true true

private def box_01100000111110 : RayRectangle := box_0110000011111.half false false

private theorem check_01100000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111110 :=
  adaptiveCornerCheck_omitted (r:=box_01100000111110) (main:=1) ![⟨(1280681587941,1280681587962),
    (4761456152524,4761456152591),
    (4604886430369,4604886430437)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01100000111111 : RayRectangle := box_0110000011111.half false true

private def box_011000001111110 : RayRectangle := box_01100000111111.half true false

private def box_0110000011111100 : RayRectangle := box_011000001111110.half false false

private def box_01100000111111000 : RayRectangle := box_0110000011111100.half true false

private def pw203 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (441965/8388608:ℚ) (94175780966,94175780972) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (8372627/8388608:ℚ) (9969821967490,9969821967494) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (2244205/8388608:ℚ) (1237106487249,1237106487269) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5718419/8388608:ℚ) (5448038487377,5448038487402) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw174,pw203,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (33/128:ℚ) (1166645387911,1166645387931) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (451069/8388608:ℚ) (97268951894,97268951900) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8330755/8388608:ℚ) (9890911938915,9890911938919) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2220541/8388608:ℚ) (1216495049971,1216495049992) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (5774851/8388608:ℚ) (5533497651854,5533497651879) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw208,pw189,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (938213/16777216:ℚ) (103505570181,103505570187) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (16690971/16777216:ℚ) (9918645966475,9918645966478) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (4411621/16777216:ℚ) (1203729374592,1203729374612) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (11513627/16777216:ℚ) (5506128762215,5506128762241) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw208,pw203,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (128/33:ℚ) (17552174504647,17552174504903) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-17/64:ℚ) (-33/128:ℚ) pw217.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-17/64:ℚ):ℝ) ((-33/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw217 (B:=(33/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw218 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw218.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw218 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000111111000 : Fin 3 → ℚ := ![(8883/32768:ℚ), (396435/524288:ℚ), (-155/256:ℚ)]

private def mixed_01100000111111000 : ℚ := (-501/256:ℚ)

private def form_01100000111111000 : CornerBilinear := cornerBilinearOf 1 shift_01100000111111000 mixed_01100000111111000

private theorem check_01100000111111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000111111000) (cross:=mixed_01100000111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000111111000) (ps:=profiles) box_01100000111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw86,pw87] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_01100000111111001 : RayRectangle := box_0110000011111100.half true true

private theorem check_01100000111111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111111001 :=
  adaptiveCornerCheck_omitted (r:=box_01100000111111001) (main:=1) ![⟨(1194785788035,1194785788056),
    (4604886430369,4604886430437),
    (4525169989478,4525169989546)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(94311922671,94311922676),
    (1749383462102,1749383462160),
    (1826887690105,1826887690165)⟩,⟨(5496991177534,5496991177560),
    (8058421710612,8058421710647),
    (7978242246333,7978242246368)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110000011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011111100 :=
  adaptiveCornerCheck_split box_0110000011111100 true check_01100000111111000 check_01100000111111001

private def box_0110000011111101 : RayRectangle := box_011000001111110.half false true

private def pw219 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (974579/16777216:ℚ) (109936101756,109936101763) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (16720141/16777216:ℚ) (9946134279555,9946134279559) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (4382451/16777216:ℚ) (1191138827179,1191138827199) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (11477261/16777216:ℚ) (5478589825510,5478589825536) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw208,pw219,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (503/8192:ℚ) (120034928497,120034928504) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8137/8192:ℚ) (9893796876969,9893796876973) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (2103/8192:ℚ) (1158775573209,1158775573229) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (5641/8192:ℚ) (5535826031587,5535826031612) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw219,![pw224,pw225,pw226,pw227]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-33/128:ℚ) (-1/4:ℚ) pw104.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-33/128:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw218.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw218 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110000011111101 : Fin 3 → ℚ := ![(16649/65536:ℚ), (6307845/8388608:ℚ), (-38387/65536:ℚ)]

private def mixed_0110000011111101 : ℚ := (-477/256:ℚ)

private def form_0110000011111101 : CornerBilinear := cornerBilinearOf 1 shift_0110000011111101 mixed_0110000011111101

private theorem check_0110000011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000011111101) (cross:=mixed_0110000011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000011111101) (ps:=profiles) box_0110000011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt39 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw43,pw86,pw87] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_011000001111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001111110 :=
  adaptiveCornerCheck_split box_011000001111110 false check_0110000011111100 check_0110000011111101

private def box_011000001111111 : RayRectangle := box_01100000111111.half true true

private theorem check_011000001111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001111111 :=
  adaptiveCornerCheck_omitted (r:=box_011000001111111) (main:=1) ![⟨(1166645387911,1166645387931),
    (4604886430369,4604886430437),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(5472189861162,5472189861187),
    (8085022628927,8085022628962),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111111 :=
  adaptiveCornerCheck_split box_01100000111111 true check_011000001111110 check_011000001111111

private theorem check_0110000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011111 :=
  adaptiveCornerCheck_split box_0110000011111 false check_01100000111110 check_01100000111111

private theorem check_011000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001111 :=
  adaptiveCornerCheck_split box_011000001111 true check_0110000011110 check_0110000011111

private theorem check_01100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000111 :=
  adaptiveCornerCheck_split box_01100000111 false check_011000001110 check_011000001111

private theorem check_0110000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000011 :=
  adaptiveCornerCheck_split box_0110000011 false check_01100000110 check_01100000111

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_split box_011000001 true check_0110000010 check_0110000011

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 false check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half true true

private def box_011000010 : RayRectangle := box_01100001.half false false

private theorem check_011000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000010 :=
  adaptiveCornerCheck_omitted (r:=box_011000010) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000011 : RayRectangle := box_01100001.half false true

private theorem check_011000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000011 :=
  adaptiveCornerCheck_omitted (r:=box_011000011) (main:=1) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_split box_01100001 false check_011000010 check_011000011

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_omitted (r:=box_0110001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def box_011010000 : RayRectangle := box_01101000.half true false

private def box_0110100000 : RayRectangle := box_011010000.half false false

private def box_01101000000 : RayRectangle := box_0110100000.half true false

private def pw228 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2170247/33554432:ℚ) (130346100552,130346100559) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (31384185/33554432:ℚ) (8994441804601,8994441804610) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (8461703/33554432:ℚ) (1126495432545,1126495432565) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (25092729/33554432:ℚ) (6309203998688,6309203998710) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw228,pw20,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (2772507/33554432:ℚ) (192167606659,192167606667) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (31830501/33554432:ℚ) (9198016569000,9198016569008) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (8015387/33554432:ℚ) (1033784617714,1033784617732) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (24490469/33554432:ℚ) (6070884309055,6070884309079) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw228,pw147,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw237.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw39.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw39 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_01101000000 : Fin 3 → ℚ := ![(-7693/262144:ℚ), (11368925/16777216:ℚ), (-276623/524288:ℚ)]

private def mixed_01101000000 : ℚ := (-66217/32768:ℚ)

private def form_01101000000 : CornerBilinear := cornerBilinearOf 1 shift_01101000000 mixed_01101000000

private theorem check_01101000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000000) (cross:=mixed_01101000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000000) (ps:=profiles) box_01101000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt30 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw238,pw43,pw40,pw17] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_01101000001 : RayRectangle := box_0110100000.half true true

private def box_011010000010 : RayRectangle := box_01101000001.half false false

private def pw239 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (552311/8388608:ℚ) (134077828278,134077828285) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (8360585/8388608:ℚ) (9947104469046,9947104469050) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (2125175/8388608:ℚ) (1134735039303,1134735039323) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (5739145/8388608:ℚ) (5479368357179,5479368357204) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw239,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2064395/33554432:ℚ) (120414397639,120414397645) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (32538613/33554432:ℚ) (9524438799495,9524438799501) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8355851/33554432:ℚ) (1104242101350,1104242101369) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (24150005/33554432:ℚ) (5937663472661,5937663472685) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw244,pw147,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (1337753/16777216:ℚ) (181620976669,181620976677) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (16488039/16777216:ℚ) (9728191758279,9728191758284) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3959193/16777216:ℚ) (1014025923551,1014025923570) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (11769447/16777216:ℚ) (5701289440967,5701289440992) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw244,pw239,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw253.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw253 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw42.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010000010 : Fin 3 → ℚ := ![(28911/131072:ℚ), (194741/262144:ℚ), (-144243/262144:ℚ)]

private def mixed_011010000010 : ℚ := (-28809/16384:ℚ)

private def form_011010000010 : CornerBilinear := cornerBilinearOf 1 shift_011010000010 mixed_011010000010

private theorem check_011010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010000010) (cross:=mixed_011010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010000010) (ps:=profiles) box_011010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw238,pw43,pw86,pw17] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_011010000011 : RayRectangle := box_01101000001.half false true

private def pw254 := cornerPower qLo qHi (790857/8388608:ℚ) (236851008546,236851008554) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (8122039/8388608:ℚ) (9501040531193,9501040531199) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (1839433/8388608:ℚ) (902610369351,902610369369) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (6024887/8388608:ℚ) (5918012989995,5918012990019) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw228,pw239,![pw254,pw255,pw256,pw257]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-3/16:ℚ) pw237.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw258 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def shift_011010000011 : Fin 3 → ℚ := ![(-202007/262144:ℚ), (4412909/8388608:ℚ), (1454507/524288:ℚ)]

private def mixed_011010000011 : ℚ := (110095/8192:ℚ)

private def form_011010000011 : CornerBilinear := cornerBilinearOf 1 shift_011010000011 mixed_011010000011

private theorem check_011010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010000011) (cross:=mixed_011010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010000011) (ps:=profiles) box_011010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt46 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw43,pw104,pw17] (by decide +kernel) (gx:=gap36Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_01101000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000001 :=
  adaptiveCornerCheck_split box_01101000001 false check_011010000010 check_011010000011

private theorem check_0110100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100000 :=
  adaptiveCornerCheck_split box_0110100000 true check_01101000000 check_01101000001

private def box_0110100001 : RayRectangle := box_011010000.half false true

private def pw259 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (781577/8388608:ℚ) (232461168053,232461168062) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (7607031/8388608:ℚ) (8564049538355,8564049538367) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1830153/8388608:ℚ) (895403584526,895403584543) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (6558455/8388608:ℚ) (6769957807194,6769957807215) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw259,pw20,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (4464823/33554432:ℚ) (408939442146,408939442158) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (31186761/33554432:ℚ) (8904929689378,8904929689388) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (6561975/33554432:ℚ) (752857521980,752857521997) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (24895305/33554432:ℚ) (6230708639985,6230708640008) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw259,pw239,![pw264,pw265,pw266,pw267]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw258.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := 4*(pw147.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw147 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw268 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw270 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_0110100001 : Fin 3 → ℚ := ![(92515/1048576:ℚ), (5869393/8388608:ℚ), (-980607/1048576:ℚ)]

private def mixed_0110100001 : ℚ := (-172667/32768:ℚ)

private def form_0110100001 : CornerBilinear := cornerBilinearOf 1 shift_0110100001 mixed_0110100001

private theorem check_0110100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100001) (cross:=mixed_0110100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100001) (ps:=profiles) box_0110100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw268,pw269,pw86,pw270] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_011010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010000 :=
  adaptiveCornerCheck_split box_011010000 false check_0110100000 check_0110100001

private def box_011010001 : RayRectangle := box_01101000.half true true

private def box_0110100010 : RayRectangle := box_011010001.half false false

private def box_01101000100 : RayRectangle := box_0110100010.half false false

private def box_011010001000 : RayRectangle := box_01101000100.half true false

private def box_0110100010000 : RayRectangle := box_011010001000.half false false

private def box_01101000100000 : RayRectangle := box_0110100010000.half true false

private def box_011010001000000 : RayRectangle := box_01101000100000.half false false

private theorem check_011010001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001000000 :=
  adaptiveCornerCheck_omitted (r:=box_011010001000000) (main:=1) ![⟨(1083720426276,1083720426295),
    (4444444444440,4444444444509),
    (4362664867607,4362664867675)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(5472189861162,5472189861187),
    (8085022628927,8085022628962),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011010001000001 : RayRectangle := box_01101000100000.half false true

private def box_0110100010000010 : RayRectangle := box_011010001000001.half true false

private def pw271 := cornerPower qLo qHi (31/128:ℚ) (1056582897622,1056582897641) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1161837/16777216:ℚ) (145250486216,145250486223) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (16663955/16777216:ℚ) (9893212524909,9893212524913) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (4176493/16777216:ℚ) (1103642070368,1103642070387) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (11552147/16777216:ℚ) (5535354402974,5535354402999) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw271,pw239,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2476365/33554432:ℚ) (160666413902,160666413910) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (33437363/33554432:ℚ) (9944758254362,9944758254365) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (8243533/33554432:ℚ) (1080809096809,1080809096828) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (22951603/33554432:ℚ) (5477485651638,5477485651664) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw271,pw276,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (15/64:ℚ) (1003074095170,1003074095188) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2439549/33554432:ℚ) (156897037116,156897037123) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (33212035/33554432:ℚ) (9838750231649,9838750231653) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (8206717/33554432:ℚ) (1073168571996,1073168572015) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (23250563/33554432:ℚ) (5590999477375,5590999477400) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw281,pw239,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (162117/2097152:ℚ) (172916545717,172916545724) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (2082491/2097152:ℚ) (9889423485021,9889423485024) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (506181/2097152:ℚ) (1050907518392,1050907518411) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (1443515/2097152:ℚ) (5532296391837,5532296391862) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw281,pw276,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-31/128:ℚ) (-15/64:ℚ) pw290.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-31/128:ℚ):ℝ) ((-15/64:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw290 (B:=(15/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw105.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100010000010 : Fin 3 → ℚ := ![(28253/131072:ℚ), (12487681/16777216:ℚ), (-72211/131072:ℚ)]

private def mixed_0110100010000010 : ℚ := (-51/32:ℚ)

private def form_0110100010000010 : CornerBilinear := cornerBilinearOf 1 shift_0110100010000010 mixed_0110100010000010

private theorem check_0110100010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100010000010) (cross:=mixed_0110100010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100010000010) (ps:=profiles) box_0110100010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw238,pw43,pw104,pw87] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_0110100010000011 : RayRectangle := box_011010001000001.half true true

private theorem check_0110100010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010000011 :=
  adaptiveCornerCheck_omitted (r:=box_0110100010000011) (main:=1) ![⟨(1029700211990,1029700212009),
    (4362664867607,4362664867675),
    (4279782806063,4279782806133)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(5521833861285,5521833861310),
    (8085022628927,8085022628962),
    (7978242246333,7978242246368)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001000001 :=
  adaptiveCornerCheck_split box_011010001000001 true check_0110100010000010 check_0110100010000011

private theorem check_01101000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000100000 :=
  adaptiveCornerCheck_split box_01101000100000 false check_011010001000000 check_011010001000001

private def box_01101000100001 : RayRectangle := box_0110100010000.half true true

private theorem check_01101000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000100001 :=
  adaptiveCornerCheck_omitted (r:=box_01101000100001) (main:=1) ![⟨(1056582897622,1056582897641),
    (4444444444440,4444444444509),
    (4279782806063,4279782806133)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110100010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010000 :=
  adaptiveCornerCheck_split box_0110100010000 true check_01101000100000 check_01101000100001

private def box_0110100010001 : RayRectangle := box_011010001000.half false true

private def box_01101000100010 : RayRectangle := box_0110100010001.half true false

private def pw291 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (2750011/33554432:ℚ) (189702142020,189702142029) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (33425861/33554432:ℚ) (9939336861661,9939336861664) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (7992891/33554432:ℚ) (1029189749321,1029189749340) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (22940101/33554432:ℚ) (5473135574937,5473135574962) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw281,pw291,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (1496051/16777216:ℚ) (216844480762,216844480771) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (16591885/16777216:ℚ) (9825482267134,9825482267139) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (3855347/16777216:ℚ) (972195302788,972195302806) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (11611149/16777216:ℚ) (5580230623400,5580230623425) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw244,pw291,![pw296,pw297,pw298,pw299]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-15/64:ℚ) (-7/32:ℚ) pw253.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-15/64:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw253 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw105.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101000100010 : Fin 3 → ℚ := ![(50723/262144:ℚ), (1551025/2097152:ℚ), (-17541/32768:ℚ)]

private def mixed_01101000100010 : ℚ := (-3067/2048:ℚ)

private def form_01101000100010 : CornerBilinear := cornerBilinearOf 1 shift_01101000100010 mixed_01101000100010

private theorem check_01101000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000100010) (cross:=mixed_01101000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000100010) (ps:=profiles) box_01101000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt49 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw238,pw43,pw104,pw87] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_01101000100011 : RayRectangle := box_0110100010001.half true true

private theorem check_01101000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000100011 :=
  adaptiveCornerCheck_omitted (r:=box_01101000100011) (main:=1) ![⟨(950598675321,950598675339),
    (4279782806063,4279782806133),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(5521833861285,5521833861310),
    (8138039096533,8138039096566),
    (7924470231221,7924470231258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110100010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010001 :=
  adaptiveCornerCheck_split box_0110100010001 true check_01101000100010 check_01101000100011

private theorem check_011010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001000 :=
  adaptiveCornerCheck_split box_011010001000 false check_0110100010000 check_0110100010001

private def box_011010001001 : RayRectangle := box_01101000100.half true true

private theorem check_011010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001001 :=
  adaptiveCornerCheck_omitted (r:=box_011010001001) (main:=1) ![⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000100 :=
  adaptiveCornerCheck_split box_01101000100 true check_011010001000 check_011010001001

private def box_01101000101 : RayRectangle := box_0110100010.half false true

private def box_011010001010 : RayRectangle := box_01101000101.half true false

private def pw300 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1657607/16777216:ℚ) (255114387794,255114387804) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (16692473/16777216:ℚ) (9920060688585,9920060688588) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3754759/16777216:ℚ) (932300507777,932300507795) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (11449593/16777216:ℚ) (5457671791478,5457671791503) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw244,pw300,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (1912575/16777216:ℚ) (320051312753,320051312764) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (16437505/16777216:ℚ) (9680977178049,9680977178054) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (3485439/16777216:ℚ) (828557537894,828557537911) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (11718913/16777216:ℚ) (5662539268609,5662539268634) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw228,pw300,![pw305,pw306,pw307,pw308]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw105.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010001010 : Fin 3 → ℚ := ![(40197/262144:ℚ), (3068467/4194304:ℚ), (-134759/262144:ℚ)]

private def mixed_011010001010 : ℚ := (-11007/8192:ℚ)

private def form_011010001010 : CornerBilinear := cornerBilinearOf 1 shift_011010001010 mixed_011010001010

private theorem check_011010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010001010) (cross:=mixed_011010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010001010) (ps:=profiles) box_011010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt59 pt50 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw43,pw104,pw87] (by decide +kernel) (gx:=gap36Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_011010001011 : RayRectangle := box_01101000101.half true true

private def box_0110100010110 : RayRectangle := box_011010001011.half false false

private theorem check_0110100010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010110 :=
  adaptiveCornerCheck_omitted (r:=box_0110100010110) (main:=1) ![⟨(848807304047,848807304064),
    (4110497302741,4110497302810),
    (3936112789734,3936112789804)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(5422711526804,5422711526829),
    (8138039096533,8138039096566),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110100010111 : RayRectangle := box_011010001011.half false true

private def pw309 := cornerPower qLo qHi (13/64:ℚ) (799522910413,799522910430) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1783919/16777216:ℚ) (286605847845,286605847855) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (16566161/16777216:ℚ) (9801348861268,9801348861273) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3618927/16777216:ℚ) (879413166873,879413166890) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (11585425/16777216:ℚ) (5560648812567,5560648812592) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw309,pw300,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (4241569/33554432:ℚ) (377007217575,377007217586) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33507167/33554432:ℚ) (9977683310809,9977683310812) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (6863009/33554432:ℚ) (808328438916,808328438932) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (22497119/33554432:ℚ) (5306572204149,5306572204175) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw309,pw259,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (4508443/33554432:ℚ) (415289781688,415289781700) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (33240293/33554432:ℚ) (9852021514659,9852021514663) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (6605595/33554432:ℚ) (760804932621,760804932637) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (22754533/33554432:ℚ) (5403129929167,5403129929192) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw228,pw259,![pw318,pw319,pw320,pw321]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-13/64:ℚ) (-3/16:ℚ) pw237.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-13/64:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw238.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw238 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100010111 : Fin 3 → ℚ := ![(16759/131072:ℚ), (12258433/16777216:ℚ), (-273749/524288:ℚ)]

private def mixed_0110100010111 : ℚ := (-4781/4096:ℚ)

private def form_0110100010111 : CornerBilinear := cornerBilinearOf 1 shift_0110100010111 mixed_0110100010111

private theorem check_0110100010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100010111) (cross:=mixed_0110100010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100010111) (ps:=profiles) box_0110100010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw268,pw43,pw253,pw87] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_011010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001011 :=
  adaptiveCornerCheck_split box_011010001011 false check_0110100010110 check_0110100010111

private theorem check_01101000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000101 :=
  adaptiveCornerCheck_split box_01101000101 true check_011010001010 check_011010001011

private theorem check_0110100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100010 :=
  adaptiveCornerCheck_split box_0110100010 false check_01101000100 check_01101000101

private def box_0110100011 : RayRectangle := box_011010001.half false true

private def pw322 := cornerPower qLo qHi (1404375/8388608:ℚ) (588493015135,588493015149) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (8032809/8388608:ℚ) (9336134664210,9336134664217) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (5935657/8388608:ℚ) (5779698501783,5779698501808) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw259,pw259,![pw322,pw323,pw322,pw324]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw105.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100011 : Fin 3 → ℚ := ![(-445157/1048576:ℚ), (2619401/4194304:ℚ), (280575/1048576:ℚ)]

private def mixed_0110100011 : ℚ := (96169/32768:ℚ)

private def form_0110100011 : CornerBilinear := cornerBilinearOf 1 shift_0110100011 mixed_0110100011

private theorem check_0110100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100011) (cross:=mixed_0110100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100011) (ps:=profiles) box_0110100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt63 pt52 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw43,pw104,pw17] (by decide +kernel) (gx:=gap37Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_011010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010001 :=
  adaptiveCornerCheck_split box_011010001 false check_0110100010 check_0110100011

private theorem check_01101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_split box_01101000 true check_011010000 check_011010001

private def box_01101001 : RayRectangle := box_0110100.half true true

private def box_011010010 : RayRectangle := box_01101001.half false false

private theorem check_011010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010010 :=
  adaptiveCornerCheck_omitted (r:=box_011010010) (main:=1) ![⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011010011 : RayRectangle := box_01101001.half false true

private def box_0110100110 : RayRectangle := box_011010011.half true false

private def box_01101001100 : RayRectangle := box_0110100110.half false false

private theorem check_01101001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001100 :=
  adaptiveCornerCheck_omitted (r:=box_01101001100) (main:=1) ![⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(5324253436601,5324253436627),
    (8243344026051,8243344026083),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01101001101 : RayRectangle := box_0110100110.half false true

private def pw325 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (2527397/16777216:ℚ) (497837072503,497837072516) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (16346971/16777216:ℚ) (9596602275107,9596602275113) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (3051685/16777216:ℚ) (671184858329,671184858345) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (11628379/16777216:ℚ) (5593360771695,5593360771720) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw325,pw259,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (6507827/33554432:ℚ) (743034864552,743034864568) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (33338061/33554432:ℚ) (9897988870729,9897988870733) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (5459251/33554432:ℚ) (562434429419,562434429433) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (21803725/33554432:ℚ) (5049688577602,5049688577628) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw325,pw228,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (7100949/33554432:ℚ) (853194792932,853194792949) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (32744939/33554432:ℚ) (9620338512391,9620338512397) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (5003797/33554432:ℚ) (489899966443,489899966456) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (22259179/33554432:ℚ) (5217892118216,5217892118242) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw259,pw228,![pw334,pw335,pw336,pw337]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw258.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw258.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101001101 : Fin 3 → ℚ := ![(11207/262144:ℚ), (6059559/8388608:ℚ), (-556537/1048576:ℚ)]

private def mixed_01101001101 : ℚ := (-1901/2048:ℚ)

private def form_01101001101 : CornerBilinear := cornerBilinearOf 1 shift_01101001101 mixed_01101001101

private theorem check_01101001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001101) (cross:=mixed_01101001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001101) (ps:=profiles) box_01101001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw253,pw43,pw237,pw87] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0110100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100110 :=
  adaptiveCornerCheck_split box_0110100110 false check_01101001100 check_01101001101

private def box_0110100111 : RayRectangle := box_011010011.half true true

private theorem check_0110100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100111 :=
  adaptiveCornerCheck_omitted (r:=box_0110100111) (main:=1) ![⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (8031758343689,8031758343724),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010011 :=
  adaptiveCornerCheck_split box_011010011 true check_0110100110 check_0110100111

private theorem check_01101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_split box_01101001 false check_011010010 check_011010011

private theorem check_0110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def pw338 := cornerPower qLo qHi (2635643/16777216:ℚ) (532052323753,532052323767) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (14141573/16777216:ℚ) (7627120959825,7627120959842) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw20,pw20,![pw338,pw339,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (1020879/4194304:ℚ) (1064955062269,1064955062288) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (3697713/4194304:ℚ) (8189553523331,8189553523345) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (496591/4194304:ℚ) (339841935550,339841935561) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3173425/4194304:ℚ) (6427037767363,6427037767385) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw20,pw259,![pw340,pw341,pw342,pw343]⟩

private def gap49Cap : ℚ := 4*(pw239.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw239 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := 4*(pw239.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw239 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw344 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_01101010 : Fin 3 → ℚ := ![(-23913/1048576:ℚ), (5752965/8388608:ℚ), (-399297/1048576:ℚ)]

private def mixed_01101010 : ℚ := (-202277/131072:ℚ)

private def form_01101010 : CornerBilinear := cornerBilinearOf 1 shift_01101010 mixed_01101010

private theorem check_01101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010) (cross:=mixed_01101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010) (ps:=profiles) box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt64 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw269,pw253,pw344] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def pw345 := cornerPower qLo qHi (6790513/33554432:ℚ) (794836930966,794836930983) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (30958223/33554432:ℚ) (8801723710048,8801723710059) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (4693361/33554432:ℚ) (442609298065,442609298077) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (24666767/33554432:ℚ) (6140296180927,6140296180950) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw239,pw259,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (8331435/33554432:ℚ) (1099132398453,1099132398473) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (31514453/33554432:ℚ) (9053686124371,9053686124380) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (4137131/33554432:ℚ) (362400558216,362400558227) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (23125845/33554432:ℚ) (5543540136447,5543540136472) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw239,pw228,![pw349,pw350,pw351,pw352]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw105.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101100 : Fin 3 → ℚ := ![(-9491/1048576:ℚ), (750655/1048576:ℚ), (-549819/1048576:ℚ)]

private def mixed_0110101100 : ℚ := (-57473/65536:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 1 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw43,pw237,pw17] (by decide +kernel) (gx:=gap51Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half true true

private def pw353 := cornerPower qLo qHi (8637613/33554432:ℚ) (1163838188259,1163838188279) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (33305427/33554432:ℚ) (9882636637840,9882636637844) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (4443309/33554432:ℚ) (405820681820,405820681832) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (20722515/33554432:ℚ) (4658601627027,4658601627054) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw259,pw13,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (309999/1048576:ℚ) (1449355916694,1449355916716) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (1000721/1048576:ℚ) (9286370880229,9286370880236) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (113391/1048576:ℚ) (294369235775,294369235785) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (673041/1048576:ℚ) (4952245537538,4952245537564) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw239,pw13,![pw357,pw358,pw359,pw360]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw237.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101101 : Fin 3 → ℚ := ![(-26303/1048576:ℚ), (12136501/16777216:ℚ), (-295913/524288:ℚ)]

private def mixed_0110101101 : ℚ := (-51869/65536:ℚ)

private def form_0110101101 : CornerBilinear := cornerBilinearOf 1 shift_0110101101 mixed_0110101101

private theorem check_0110101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101101) (cross:=mixed_0110101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101101) (ps:=profiles) box_0110101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt72 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw43,pw268,pw87] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_011010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private def pw361 := cornerPower qLo qHi (11260171/33554432:ℚ) (1771752306367,1771752306391) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (30682869/33554432:ℚ) (8677966808238,8677966808249) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (2871563/33554432:ℚ) (203162730039,203162730048) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (22294261/33554432:ℚ) (5230932472685,5230932472711) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw20,pw13,![pw361,pw362,pw363,pw364]⟩

private def gap53Cap : ℚ := 4*(pw147.cert.values.hi)

private theorem gap53 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_uniform pw147 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw258.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw365 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_011010111 : Fin 3 → ℚ := ![(-364259/1048576:ℚ), (11703323/16777216:ℚ), (-995987/2097152:ℚ)]

private def mixed_011010111 : ℚ := (9079/32768:ℚ)

private def form_011010111 : CornerBilinear := cornerBilinearOf 1 shift_011010111 mixed_011010111

private theorem check_011010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010111) (cross:=mixed_011010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010111) (ps:=profiles) box_011010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt73 pt69 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw269,pw268,pw365] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_01101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private theorem check_0110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_omitted (r:=box_0110110) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def box_01101110 : RayRectangle := box_0110111.half false false

private theorem check_01101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101110 :=
  adaptiveCornerCheck_omitted (r:=box_01101110) (main:=1) ![⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(3669518874201,3669518874229),
    (8031758343689,8031758343724),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01101111 : RayRectangle := box_0110111.half false true

private def box_011011110 : RayRectangle := box_01101111.half false false

private theorem check_011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011110 :=
  adaptiveCornerCheck_omitted (r:=box_011011110) (main:=1) ![⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(4195786660534,4195786660562),
    (8243344026051,8243344026083),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011011111 : RayRectangle := box_01101111.half false true

private theorem check_011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011111 :=
  adaptiveCornerCheck_omitted (r:=box_011011111) (main:=1) ![⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(4560896427484,4560896427511),
    (8451144436577,8451144436606),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101111 :=
  adaptiveCornerCheck_split box_01101111 false check_011011110 check_011011111

private theorem check_0110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_split box_0110111 false check_01101110 check_01101111

private theorem check_011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_omitted (r:=box_0111) (main:=1) ![⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

def weights : Fin 8 → Fin 4 → ℚ := ![![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)], ![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)], ![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)], ![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_01.horizontal.Contains x := hx
  have hY : box_01.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_01 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox11Ray1R01
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)], ![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)], ![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)], ![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox11Ray1R01.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

