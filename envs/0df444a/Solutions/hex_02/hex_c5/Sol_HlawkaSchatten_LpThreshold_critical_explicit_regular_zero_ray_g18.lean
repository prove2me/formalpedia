-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:27:12.466076+00:00
-- url     : https://prove2.me/submissions/5bff77d9-3fb1-4224-9b9e-53d20af0f08b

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

namespace HlawkaExplicitZeroBox011Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(13/60:ℚ), (47/120:ℚ), (47/120:ℚ), (0:ℚ)],![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (1551/4000:ℚ), (1551/4000:ℚ), (1/100:ℚ)],![(1624161241/4194304000:ℚ), (3269333597/8388608000:ℚ), (1870951921/8388608000:ℚ)]⟩,
  ⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8315614053/20971520000:ℚ), (7978526007/20971520000:ℚ), (233868997/1048576000:ℚ)]⟩,
  ⟨![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)],![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)]⟩,
  ⟨![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)],![(1742709729/4194304000:ℚ), (1758339339/4194304000:ℚ), (173313733/1048576000:ℚ)]⟩,
  ⟨![(19/120:ℚ), (229/600:ℚ), (23/50:ℚ), (0:ℚ)],![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ)]⟩,
  ⟨![(627/4000:ℚ), (7557/20000:ℚ), (2277/5000:ℚ), (1/100:ℚ)],![(19053438441/41943040000:ℚ), (7978526207/20971520000:ℚ), (1386509829/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (24616019/33554432:ℚ) (6120285884219,6120285884242) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (42492845/33554432:ℚ) (14539957368238,14539957368278) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (695839/2097152:ℚ) (1740247247147,1740247247170) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2449889/2097152:ℚ) (12794140590973,12794140590997) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1744415/2097152:ℚ) (7468519964508,7468519964526) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (17958787/33554432:ℚ) (3713005958074,3713005958102) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32372861/33554432:ℚ) (9447654905771,9447654905777) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (34736003/33554432:ℚ) (10563842324908,10563842324915) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4838459/33554432:ℚ) (464492449531,464492449544) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28715973/33554432:ℚ) (7812944923689,7812944923705) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21615675/33554432:ℚ) (4980834764180,4980834764207) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(2562649/16777216:ℚ), (1227955/4194304:ℚ), (-4369453/8388608:ℚ)]

private def mixed_0000 : ℚ := (362267/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (4893355/33554432:ℚ) (472872908936,472872908949) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (37049685/33554432:ℚ) (11700603756440,11700603756455) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (30059179/33554432:ℚ) (8400051330542,8400051330555) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (95483/33554432:ℚ) (922496413,922496416) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (25261307/33554432:ℚ) (6376516898659,6376516898681) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (25070341/33554432:ℚ) (6300284353001,6300284353024) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16681733/33554432:ℚ) (3303315467933,3303315467961) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(1008135/2097152:ℚ), (4705897/8388608:ℚ), (566489/4194304:ℚ)]

private def mixed_00010 : ℚ := (1306127/2097152:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private def pw32 := cornerPower qLo qHi (2076135/33554432:ℚ) (121501558747,121501558754) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (35672601/33554432:ℚ) (11018844271522,11018844271532) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (31436263/33554432:ℚ) (9018109029003,9018109029012) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1941189/33554432:ℚ) (109224566905,109224566912) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31613243/33554432:ℚ) (9098710268765,9098710268774) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (27107013/33554432:ℚ) (7130571423085,7130571423105) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (10329797/33554432:ℚ) (1545400651004,1545400651026) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (53235/33554432:ℚ) (365438295,365438298) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29413363/33554432:ℚ) (8115810335479,8115810335494) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29306893/33554432:ℚ) (8069297460753,8069297460768) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8335373/33554432:ℚ) (1099955938901,1099955938920) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw26,![pw40,pw41,pw42,pw43]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0001100 : Fin 3 → ℚ := ![(10809835/16777216:ℚ), (1443865/2097152:ℚ), (642779/524288:ℚ)]

private def mixed_0001100 : ℚ := (205699/131072:ℚ)

private def form_0001100 : CornerBilinear := cornerBilinearOf 0 shift_0001100 mixed_0001100

private theorem check_0001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100) (cross:=mixed_0001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100) (ps:=profiles) box_0001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001101 : RayRectangle := box_000110.half true true

private def box_00011010 : RayRectangle := box_0001101.half true false

private def pw50 := cornerPower qLo qHi (422465/16777216:ℚ) (29225182926,29225182930) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (17403327/16777216:ℚ) (10597917459463,10597917459470) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (16151105/16777216:ℚ) (9414995907891,9414995907898) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw50,pw51,pw52,pw50]⟩

private def pw53 := cornerPower qLo qHi (258201/8388608:ℚ) (40175519387,40175519392) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (7073945/8388608:ℚ) (7632521653143,7632521653160) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (7606119/8388608:ℚ) (8562422257237,8562422257248) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (1838951/8388608:ℚ) (902235526625,902235526643) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw44,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw58.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00011010 : Fin 3 → ℚ := ![(9886549/16777216:ℚ), (1284103/2097152:ℚ), (823915/1048576:ℚ)]

private def mixed_00011010 : ℚ := (62909/65536:ℚ)

private def form_00011010 : CornerBilinear := cornerBilinearOf 0 shift_00011010 mixed_00011010

private theorem check_00011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011010) (cross:=mixed_00011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011010) (ps:=profiles) box_00011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw59,pw60,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00011011 : RayRectangle := box_0001101.half true true

private def box_000110110 : RayRectangle := box_00011011.half false false

private theorem check_000110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110110 :=
  adaptiveCornerCheck_omitted (r:=box_000110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000110111 : RayRectangle := box_00011011.half false true

private def pw61 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw61,pw44,![pw62,pw63,pw63,pw26]⟩

private def pw64 := cornerPower qLo qHi (153099/8388608:ℚ) (17546798538,17546798542) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (7493131/8388608:ℚ) (8361702602913,8361702602926) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (8235509/8388608:ℚ) (9712279346370,9712279346375) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (895477/8388608:ℚ) (288399314769,288399314779) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw61,pw62,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (444025/8388608:ℚ) (94872453734,94872453740) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (6735481/8388608:ℚ) (7061863811751,7061863811770) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (7944583/8388608:ℚ) (9174134390846,9174134390854) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1653127/8388608:ℚ) (762067282724,762067282741) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw35,pw62,![pw68,pw69,pw70,pw71]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_000110111 : Fin 3 → ℚ := ![(2004723/4194304:ℚ), (116681/262144:ℚ), (-60015/131072:ℚ)]

private def mixed_000110111 : ℚ := (-32725/32768:ℚ)

private def form_000110111 : CornerBilinear := cornerBilinearOf 0 shift_000110111 mixed_000110111

private theorem check_000110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110111) (cross:=mixed_000110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110111) (ps:=profiles) box_000110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw48,pw72,pw27] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011011 :=
  adaptiveCornerCheck_split box_00011011 false check_000110110 check_000110111

private theorem check_0001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_split box_0001101 true check_00011010 check_00011011

private theorem check_000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def pw73 := cornerPower qLo qHi (2223327/16777216:ℚ) (406305008483,406305008495) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (10611935/16777216:ℚ) (4838501005961,4838501005988) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (14553889/16777216:ℚ) (7982576469887,7982576469902) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (6165281/16777216:ℚ) (2046023304947,2046023304972) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw62,![pw73,pw74,pw75,pw76]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111 : Fin 3 → ℚ := ![(3494727/8388608:ℚ), (761875/2097152:ℚ), (-1424631/4194304:ℚ)]

private def mixed_000111 : ℚ := (-316941/524288:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 0 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt5 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw60,pw60,pw14] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw77 := cornerPower qLo qHi (5905719/16777216:ℚ) (1911187619923,1911187619947) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (10871497/16777216:ℚ) (5027414012212,5027414012239) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (22682935/16777216:ℚ) (16128625646027,16128625646082) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw62,pw0,![pw77,pw78,pw77,pw79]⟩

private def pw80 := cornerPower qLo qHi (40001/8388608:ℚ) (2090840297,2090840300) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (4234305/8388608:ℚ) (3383859554842,3383859554870) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (4154303/8388608:ℚ) (3283088204530,3283088204558) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (8348607/8388608:ℚ) (9924526688059,9924526688063) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw62,pw3,![pw80,pw81,pw82,pw83]⟩

private def gap9Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw85 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2322885/8388608:ℚ), (4539031/8388608:ℚ), (-1791417/4194304:ℚ)]

private def mixed_0010 : ℚ := (574443/2097152:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 0 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw60,pw31,pw85] (by decide +kernel) (gx:=gap9Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw86 := cornerPower qLo qHi (1993599/33554432:ℚ) (113935306358,113935306365) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (23172225/33554432:ℚ) (5561171825863,5561171825888) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (18770815/33554432:ℚ) (3982599563278,3982599563306) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (27159423/33554432:ℚ) (7152435003230,7152435003249) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (7566689/33554432:ℚ) (943575171393,943575171411) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (15955297/33554432:ℚ) (3078242169163,3078242169190) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (25987743/33554432:ℚ) (6669584148285,6669584148306) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (17599135/33554432:ℚ) (3595842637996,3595842638023) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw13,pw62,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(1522623/4194304:ℚ), (1074269/4194304:ℚ), (-1446855/8388608:ℚ)]

private def mixed_00110 : ℚ := (-275175/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 0 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw94,pw94,pw95] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def pw96 := cornerPower qLo qHi (2766379/8388608:ℚ) (1723453561610,1723453561634) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (5622229/8388608:ℚ) (5303505777682,5303505777707) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw96,pw96,pw97,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_00111 : Fin 3 → ℚ := ![(1427925/4194304:ℚ), (695477/4194304:ℚ), (-314613/1048576:ℚ)]

private def mixed_00111 : ℚ := (-168153/262144:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw98,pw99,pw72] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half false false

private def box_0100000 : RayRectangle := box_010000.half true false

private def box_01000000 : RayRectangle := box_0100000.half true false

private def box_010000000 : RayRectangle := box_01000000.half false false

private theorem check_010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000000 :=
  adaptiveCornerCheck_omitted (r:=box_010000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000001 : RayRectangle := box_01000000.half false true

private def box_0100000010 : RayRectangle := box_010000001.half true false

private def box_01000000100 : RayRectangle := box_0100000010.half false false

private def box_010000001000 : RayRectangle := box_01000000100.half true false

private theorem check_010000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000001000 :=
  adaptiveCornerCheck_omitted (r:=box_010000001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(486326261651,486326261664),
    (3756064194031,3756064194101),
    (2740331535159,2740331535227)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000001001 : RayRectangle := box_01000000100.half true true

private theorem check_010000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000001001 :=
  adaptiveCornerCheck_omitted (r:=box_010000001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(407724319354,407724319366),
    (3569670374969,3569670375039),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000100 :=
  adaptiveCornerCheck_split box_01000000100 true check_010000001000 check_010000001001

private def box_01000000101 : RayRectangle := box_0100000010.half false true

private def pw100 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1092363/33554432:ℚ) (43909032033,43909032038) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (28355339/33554432:ℚ) (7658000511875,7658000511891) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32462069/33554432:ℚ) (9488951619094,9488951619100) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (5199093/33554432:ℚ) (520549475774,520549475787) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw100,pw62,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (403611/8388608:ℚ) (81555314593,81555314599) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (6957211/8388608:ℚ) (7433858792815,7433858792833) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8247141/8388608:ℚ) (9734030557396,9734030557401) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1169253/8388608:ℚ) (440168095356,440168095368) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw100,pw57,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (2198247/33554432:ℚ) (133021562239,133021562246) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (26315495/33554432:ℚ) (6803394835983,6803394836003) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32404761/33554432:ℚ) (9462414613103,9462414613109) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (6190361/33554432:ℚ) (686410265575,686410265591) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw35,pw57,![pw109,pw110,pw111,pw112]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_01000000101 : Fin 3 → ℚ := ![(424767/1048576:ℚ), (364839/1048576:ℚ), (1301349/524288:ℚ)]

private def mixed_01000000101 : ℚ := (49967/16384:ℚ)

private def form_01000000101 : CornerBilinear := cornerBilinearOf 0 shift_01000000101 mixed_01000000101

private theorem check_01000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000000101) (cross:=mixed_01000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000000101) (ps:=profiles) box_01000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt13 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw94,pw72,pw115] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000010 :=
  adaptiveCornerCheck_split box_0100000010 false check_01000000100 check_01000000101

private def box_0100000011 : RayRectangle := box_010000001.half true true

private def box_01000000110 : RayRectangle := box_0100000011.half false false

private theorem check_01000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000110 :=
  adaptiveCornerCheck_omitted (r:=box_01000000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000000111 : RayRectangle := box_0100000011.half false true

private def pw116 := cornerPower qLo qHi (67927/1048576:ℚ) (130671526931,130671526938) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (854359/1048576:ℚ) (7227739731583,7227739731602) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1046185/1048576:ℚ) (9963883236616,9963883236620) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (128681/1048576:ℚ) (359719242027,359719242038) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw100,pw44,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (2791405/33554432:ℚ) (194247813437,194247813445) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (25860077/33554432:ℚ) (6617728083603,6617728083624) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (32860179/33554432:ℚ) (9674055914009,9674055914014) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (5597203/33554432:ℚ) (585126429655,585126429669) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw35,pw44,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw124.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_01000000111 : Fin 3 → ℚ := ![(8573747/16777216:ℚ), (498711/1048576:ℚ), (-238063/262144:ℚ)]

private def mixed_01000000111 : ℚ := (-16969/16384:ℚ)

private def form_01000000111 : CornerBilinear := cornerBilinearOf 0 shift_01000000111 mixed_01000000111

private theorem check_01000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000000111) (cross:=mixed_01000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000000111) (ps:=profiles) box_01000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw17,pw72,pw125] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000011 :=
  adaptiveCornerCheck_split box_0100000011 false check_01000000110 check_01000000111

private theorem check_010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000001 :=
  adaptiveCornerCheck_split box_010000001 true check_0100000010 check_0100000011

private theorem check_01000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000 :=
  adaptiveCornerCheck_split box_01000000 false check_010000000 check_010000001

private def box_01000001 : RayRectangle := box_0100000.half true true

private def box_010000010 : RayRectangle := box_01000001.half false false

private theorem check_010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000010 :=
  adaptiveCornerCheck_omitted (r:=box_010000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000011 : RayRectangle := box_01000001.half false true

private def box_0100000110 : RayRectangle := box_010000011.half false false

private theorem check_0100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000110 :=
  adaptiveCornerCheck_omitted (r:=box_0100000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100000111 : RayRectangle := box_010000011.half false true

private def box_01000001110 : RayRectangle := box_0100000111.half true false

private def box_010000011100 : RayRectangle := box_01000001110.half false false

private theorem check_010000011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000011100 :=
  adaptiveCornerCheck_omitted (r:=box_010000011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(370370370368,370370370380),
    (3376097236044,3376097236114),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000011101 : RayRectangle := box_01000001110.half false true

private def box_0100000111010 : RayRectangle := box_010000011101.half true false

private def pw126 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1238971/16777216:ℚ) (160828610599,160828610606) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (13297595/16777216:ℚ) (6918359355491,6918359355511) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (16586821/16777216:ℚ) (9820729658378,9820729658382) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2431045/16777216:ℚ) (468093193186,468093193199) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw126,pw44,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (173531/2097152:ℚ) (192606009378,192606009387) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1648091/2097152:ℚ) (6825519334079,6825519334099) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2087461/2097152:ℚ) (9926857478871,9926857478875) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (285221/2097152:ℚ) (423361888883,423361888895) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw126,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (193565/2097152:ℚ) (229021327265,229021327274) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1602589/2097152:ℚ) (6529261972976,6529261972998) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2067427/2097152:ℚ) (9776280820135,9776280820140) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (330723/2097152:ℚ) (535300620808,535300620822) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw35,pw131,![pw136,pw137,pw138,pw139]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw58.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100000111010 : Fin 3 → ℚ := ![(8365015/16777216:ℚ), (239149/524288:ℚ), (-213435/262144:ℚ)]

private def mixed_0100000111010 : ℚ := (-7081/8192:ℚ)

private def form_0100000111010 : CornerBilinear := cornerBilinearOf 0 shift_0100000111010 mixed_0100000111010

private theorem check_0100000111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100000111010) (cross:=mixed_0100000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100000111010) (ps:=profiles) box_0100000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw95,pw72,pw125] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0100000111011 : RayRectangle := box_010000011101.half true true

private theorem check_0100000111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000111011 :=
  adaptiveCornerCheck_omitted (r:=box_0100000111011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010000011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000011101 :=
  adaptiveCornerCheck_split box_010000011101 true check_0100000111010 check_0100000111011

private theorem check_01000001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001110 :=
  adaptiveCornerCheck_split box_01000001110 false check_010000011100 check_010000011101

private def box_01000001111 : RayRectangle := box_0100000111.half true true

private theorem check_01000001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001111 :=
  adaptiveCornerCheck_omitted (r:=box_01000001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000111 :=
  adaptiveCornerCheck_split box_0100000111 true check_01000001110 check_01000001111

private theorem check_010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000011 :=
  adaptiveCornerCheck_split box_010000011 false check_0100000110 check_0100000111

private theorem check_01000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001 :=
  adaptiveCornerCheck_split box_01000001 false check_010000010 check_010000011

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_split box_0100000 true check_01000000 check_01000001

private def box_0100001 : RayRectangle := box_010000.half true true

private def box_01000010 : RayRectangle := box_0100001.half false false

private theorem check_01000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010 :=
  adaptiveCornerCheck_omitted (r:=box_01000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000011 : RayRectangle := box_0100001.half false true

private theorem check_01000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000011 :=
  adaptiveCornerCheck_omitted (r:=box_01000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_split box_0100001 false check_01000010 check_01000011

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 true check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half false true

private def box_0100010 : RayRectangle := box_010001.half true false

private def box_01000100 : RayRectangle := box_0100010.half true false

private def pw141 := cornerPower qLo qHi (2900133/16777216:ℚ) (619127288266,619127288281) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (10240165/16777216:ℚ) (4572603328503,4572603328530) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (14925659/16777216:ℚ) (8308172232304,8308172232318) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (5488475/16777216:ℚ) (1701641588708,1701641588731) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw141,pw142,pw143,pw144]⟩

private def gap15Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_01000100 : Fin 3 → ℚ := ![(3494727/8388608:ℚ), (761875/2097152:ℚ), (-490825/524288:ℚ)]

private def mixed_01000100 : ℚ := (-338307/262144:ℚ)

private def form_01000100 : CornerBilinear := cornerBilinearOf 0 shift_01000100 mixed_01000100

private theorem check_01000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000100) (cross:=mixed_01000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000100) (ps:=profiles) box_01000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt24 pt14 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw95,pw72,pw145] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01000101 : RayRectangle := box_0100010.half true true

private def box_010001010 : RayRectangle := box_01000101.half false false

private def box_0100010100 : RayRectangle := box_010001010.half false false

private def box_01000101000 : RayRectangle := box_0100010100.half true false

private def pw146 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (3408001/33554432:ℚ) (266523626488,266523626497) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (25428097/33554432:ℚ) (6443374964287,6443374964309) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33292159/33554432:ℚ) (9876397398184,9876397398188) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4980607/33554432:ℚ) (486306298017,486306298030) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw35,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3607759/33554432:ℚ) (291705224549,291705224559) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (24579279/33554432:ℚ) (6105814090332,6105814090355) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (32043825/33554432:ℚ) (9295911250144,9295911250151) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6878001/33554432:ℚ) (811128897538,811128897554) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw151,pw44,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (127649/1048576:ℚ) (355157540191,355157540202) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (750241/1048576:ℚ) (5882309193678,5882309193702) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1019231/1048576:ℚ) (9560084021807,9560084021813) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (200031/1048576:ℚ) (723794616305,723794616321) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw151,pw146,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw160.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw58.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000101000 : Fin 3 → ℚ := ![(2072667/16777216:ℚ), (-5869/131072:ℚ), (98921/32768:ℚ)]

private def mixed_01000101000 : ℚ := (139587/32768:ℚ)

private def form_01000101000 : CornerBilinear := cornerBilinearOf 0 shift_01000101000 mixed_01000101000

private theorem check_01000101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000101000) (cross:=mixed_01000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000101000) (ps:=profiles) box_01000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw72,pw115] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01000101001 : RayRectangle := box_0100010100.half true true

private def box_010001010010 : RayRectangle := box_01000101001.half false false

private def box_0100010100100 : RayRectangle := box_010001010010.half true false

private def pw161 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3723851/33554432:ℚ) (306722060414,306722060424) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (25219659/33554432:ℚ) (6359862409320,6359862409342) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33500597/33554432:ℚ) (9974582670001,9974582670004) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (4664757/33554432:ℚ) (438341470760,438341470772) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw35,pw161,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (935685/8388608:ℚ) (309191645897,309191645907) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6178565/8388608:ℚ) (6159044835940,6159044835963) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8239355/8388608:ℚ) (9719469171085,9719469171090) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1423611/8388608:ℚ) (601320015225,601320015239) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw166,pw146,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (4064315/33554432:ℚ) (352343095462,352343095473) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (24511547/33554432:ℚ) (6079167783626,6079167783650) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (33160133/33554432:ℚ) (9814391821411,9814391821415) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (5372869/33554432:ℚ) (548394591930,548394591944) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw166,pw161,![pw171,pw172,pw173,pw174]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw98.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw114.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100010100100 : Fin 3 → ℚ := ![(8054979/16777216:ℚ), (223899/524288:ℚ), (-95553/131072:ℚ)]

private def mixed_0100010100100 : ℚ := (-5725/8192:ℚ)

private def form_0100010100100 : CornerBilinear := cornerBilinearOf 0 shift_0100010100100 mixed_0100010100100

private theorem check_0100010100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100010100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100010100100) (cross:=mixed_0100010100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100010100100) (ps:=profiles) box_0100010100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw72,pw125] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0100010100101 : RayRectangle := box_010001010010.half true true

private theorem check_0100010100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100010100101 :=
  adaptiveCornerCheck_omitted (r:=box_0100010100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(334358031722,334358031733),
    (2740331535159,2740331535227),
    (2962962962958,2962962963027)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010001010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001010010 :=
  adaptiveCornerCheck_split box_010001010010 true check_0100010100100 check_0100010100101

private def box_010001010011 : RayRectangle := box_01000101001.half false true

private def pw175 := cornerPower qLo qHi (4390065/33554432:ℚ) (398140172899,398140172911) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (24313009/33554432:ℚ) (6001309503651,6001309503675) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33358671/33554432:ℚ) (9907689102719,9907689102723) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (5047119/33554432:ℚ) (496639537550,496639537563) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw166,pw26,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (4742577/33554432:ℚ) (449988169130,449988169143) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (23616945/33554432:ℚ) (5731281431448,5731281431472) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (33006159/33554432:ℚ) (9742260660889,9742260660894) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (5743183/33554432:ℚ) (609497777768,609497777783) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw151,pw26,![pw179,pw180,pw181,pw182]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw160.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw114.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010001010011 : Fin 3 → ℚ := ![(7833203/16777216:ℚ), (13357/32768:ℚ), (-364169/524288:ℚ)]

private def mixed_010001010011 : ℚ := (-2621/4096:ℚ)

private def form_010001010011 : CornerBilinear := cornerBilinearOf 0 shift_010001010011 mixed_010001010011

private theorem check_010001010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001010011) (cross:=mixed_010001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001010011) (ps:=profiles) box_010001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt31 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw15,pw72,pw115] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_01000101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000101001 :=
  adaptiveCornerCheck_split box_01000101001 false check_010001010010 check_010001010011

private theorem check_0100010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100010100 :=
  adaptiveCornerCheck_split box_0100010100 true check_01000101000 check_01000101001

private def box_0100010101 : RayRectangle := box_010001010.half false true

private def pw183 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (4312905/33554432:ℚ) (387106186377,387106186388) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (23187273/33554432:ℚ) (5566896869804,5566896869829) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (31338679/33554432:ℚ) (8973780070893,8973780070903) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (8270007/33554432:ℚ) (1086315673941,1086315673961) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw183,pw44,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (2820731/16777216:ℚ) (592476667746,592476667760) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (11209339/16777216:ℚ) (5277276364316,5277276364341) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16053637/16777216:ℚ) (9325101832779,9325101832787) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3470725/16777216:ℚ) (823020492951,823020492968) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw183,pw26,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw192.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw58.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100010101 : Fin 3 → ℚ := ![(4339399/8388608:ℚ), (537169/1048576:ℚ), (-2217371/1048576:ℚ)]

private def mixed_0100010101 : ℚ := (-193739/65536:ℚ)

private def form_0100010101 : CornerBilinear := cornerBilinearOf 0 shift_0100010101 mixed_0100010101

private theorem check_0100010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100010101) (cross:=mixed_0100010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100010101) (ps:=profiles) box_0100010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw15,pw72,pw27] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001010 :=
  adaptiveCornerCheck_split box_010001010 false check_0100010100 check_0100010101

private def box_010001011 : RayRectangle := box_01000101.half false true

private def pw193 := cornerPower qLo qHi (7199915/33554432:ℚ) (872118235702,872118235719) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (19782827/33554432:ℚ) (4328247293772,4328247293799) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (30548821/33554432:ℚ) (8617953755780,8617953755791) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (9577301/33554432:ℚ) (1370809837135,1370809837157) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw193,pw194,pw195,pw196]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010001011 : Fin 3 → ℚ := ![(6711523/16777216:ℚ), (680883/2097152:ℚ), (-635441/1048576:ℚ)]

private def mixed_010001011 : ℚ := (-17773/32768:ℚ)

private def form_010001011 : CornerBilinear := cornerBilinearOf 0 shift_010001011 mixed_010001011

private theorem check_010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001011) (cross:=mixed_010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001011) (ps:=profiles) box_010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt28 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw98,pw60,pw28] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_01000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000101 :=
  adaptiveCornerCheck_split box_01000101 false check_010001010 check_010001011

private theorem check_0100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100010 :=
  adaptiveCornerCheck_split box_0100010 true check_01000100 check_01000101

private def box_0100011 : RayRectangle := box_010001.half true true

private def box_01000110 : RayRectangle := box_0100011.half false false

private def box_010001100 : RayRectangle := box_01000110.half true false

private def box_0100011000 : RayRectangle := box_010001100.half false false

private def box_01000110000 : RayRectangle := box_0100011000.half true false

private def box_010001100000 : RayRectangle := box_01000110000.half false false

private theorem check_010001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001100000 :=
  adaptiveCornerCheck_omitted (r:=box_010001100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(446386514298,446386514310),
    (2962962962958,2962962963027),
    (3376097236044,3376097236114)⟩,⟨(370370370368,370370370380),
    (3376097236044,3376097236114),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010001100001 : RayRectangle := box_01000110000.half false true

private def box_0100011000010 : RayRectangle := box_010001100001.half true false

private def box_01000110000100 : RayRectangle := box_0100011000010.half false false

private theorem check_01000110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110000100 :=
  adaptiveCornerCheck_omitted (r:=box_01000110000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5823155146076,5823155146100),
    (8243344026051,8243344026083),
    (8138039096533,8138039096566)⟩,⟨(407724319354,407724319366),
    (2962962962958,2962962963027),
    (3174304101681,3174304101751)⟩,⟨(527515193131,527515193144),
    (3569670374969,3569670375039),
    (3174304101681,3174304101751)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000110000101 : RayRectangle := box_0100011000010.half false true

private def pw197 := cornerPower qLo qHi (45/64:ℚ) (5722058739749,5722058739773) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4565503/33554432:ℚ) (423651148878,423651148890) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (23964159/33554432:ℚ) (5865404644693,5865404644717) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (33183233/33554432:ℚ) (9825230256207,9825230256211) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (5395969/33554432:ℚ) (552136243441,552136243455) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw197,pw26,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (9/64:ℚ) (446386514298,446386514310) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2448793/16777216:ℚ) (473521109687,473521109699) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (11885977/16777216:ℚ) (5791017423510,5791017423534) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (16687719/16777216:ℚ) (9915583188151,9915583188154) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (2531943/16777216:ℚ) (499257079713,499257079726) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw197,pw202,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (5077045/33554432:ℚ) (501314921719,501314921732) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (23427125/33554432:ℚ) (5658442143231,5658442143256) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (33195979/33554432:ℚ) (9831212522366,9831212522371) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (5408715/33554432:ℚ) (554204810287,554204810301) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw151,pw202,![pw207,pw208,pw209,pw210]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-45/64:ℚ) (-11/16:ℚ) pw160.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-45/64:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (9/64:ℚ) pw45.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((9/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000110000101 : Fin 3 → ℚ := ![(7758647/16777216:ℚ), (52075/131072:ℚ), (-11079/16384:ℚ)]

private def mixed_01000110000101 : ℚ := (-2385/4096:ℚ)

private def form_01000110000101 : CornerBilinear := cornerBilinearOf 0 shift_01000110000101 mixed_01000110000101

private theorem check_01000110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000110000101) (cross:=mixed_01000110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000110000101) (ps:=profiles) box_01000110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw98,pw72,pw125] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0100011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011000010 :=
  adaptiveCornerCheck_split box_0100011000010 false check_01000110000100 check_01000110000101

private def box_0100011000011 : RayRectangle := box_010001100001.half true true

private theorem check_0100011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011000011 :=
  adaptiveCornerCheck_omitted (r:=box_0100011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(486326261651,486326261664),
    (3174304101681,3174304101751),
    (3376097236044,3376097236114)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001100001 :=
  adaptiveCornerCheck_split box_010001100001 true check_0100011000010 check_0100011000011

private theorem check_01000110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110000 :=
  adaptiveCornerCheck_split box_01000110000 false check_010001100000 check_010001100001

private def box_01000110001 : RayRectangle := box_0100011000.half true true

private theorem check_01000110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110001 :=
  adaptiveCornerCheck_omitted (r:=box_01000110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011000 :=
  adaptiveCornerCheck_split box_0100011000 true check_01000110000 check_01000110001

private def box_0100011001 : RayRectangle := box_010001100.half false true

private def box_01000110010 : RayRectangle := box_0100011001.half true false

private def pw211 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (5414913/33554432:ℚ) (555211724029,555211724043) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (23240705/33554432:ℚ) (5587242747915,5587242747940) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (33382399/33554432:ℚ) (9918861184044,9918861184047) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5070847/33554432:ℚ) (500345271589,500345271602) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw151,pw211,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (1539167/8388608:ℚ) (680498270944,680498270959) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (5471327/8388608:ℚ) (5079668281487,5079668281513) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8160161/8388608:ℚ) (9571818187134,9571818187140) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1606561/8388608:ℚ) (728325504880,728325504896) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw183,pw211,![pw216,pw217,pw218,pw219]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000110010 : Fin 3 → ℚ := ![(-64921/524288:ℚ), (-478829/1048576:ℚ), (790191/262144:ℚ)]

private def mixed_01000110010 : ℚ := (78565/16384:ℚ)

private def form_01000110010 : CornerBilinear := cornerBilinearOf 0 shift_01000110010 mixed_01000110010

private theorem check_01000110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000110010) (cross:=mixed_01000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000110010) (ps:=profiles) box_01000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt43 pt38 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw98,pw72,pw115] (by decide +kernel) (gx:=gap22Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01000110011 : RayRectangle := box_0100011001.half true true

private def box_010001100110 : RayRectangle := box_01000110011.half false false

private def box_0100011001100 : RayRectangle := box_010001100110.half true false

private def box_01000110011000 : RayRectangle := box_0100011001100.half false false

private theorem check_01000110011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110011000 :=
  adaptiveCornerCheck_omitted (r:=box_01000110011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5422711526804,5422711526829),
    (8031758343689,8031758343724),
    (7924470231221,7924470231258)⟩,⟨(569926980189,569926980203),
    (3376097236044,3376097236114),
    (3569670374969,3569670375039)⟩,⟨(527515193131,527515193144),
    (3569670374969,3569670375039),
    (3174304101681,3174304101751)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000110011001 : RayRectangle := box_0100011001100.half false true

private def pw220 := cornerPower qLo qHi (43/64:ℚ) (5324253436601,5324253436627) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (87471/524288:ℚ) (585282352096,585282352111) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (357807/524288:ℚ) (5457846313767,5457846313792) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (518737/524288:ℚ) (9832709472441,9832709472445) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (84561/524288:ℚ) (554722804114,554722804128) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw220,pw211,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (11/64:ℚ) (613537095697,613537095711) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (5941333/33554432:ℚ) (643162313730,643162313745) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (22718549/33554432:ℚ) (5389593473991,5389593474016) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33380267/33554432:ℚ) (9917857164081,9917857164084) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (5068715/33554432:ℚ) (500011889646,500011889659) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw220,pw225,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (5782857/33554432:ℚ) (616184606640,616184606655) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (22560073/33554432:ℚ) (5330127288350,5330127288375) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (33014455/33554432:ℚ) (9746142025281,9746142025286) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (5751479/33554432:ℚ) (610893794474,610893794488) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw230,pw211,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (6128125/33554432:ℚ) (675504711443,675504711458) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (22381053/33554432:ℚ) (5263245576529,5263245576555) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (33193475/33554432:ℚ) (9830037177438,9830037177442) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (5406211/33554432:ℚ) (553798207178,553798207191) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw230,pw225,![pw235,pw236,pw237,pw238]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-43/64:ℚ) (-21/32:ℚ) pw31.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-43/64:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (11/64:ℚ) pw46.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((11/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000110011001 : Fin 3 → ℚ := ![(7562273/16777216:ℚ), (98221/262144:ℚ), (-85221/131072:ℚ)]

private def mixed_01000110011001 : ℚ := (-2079/4096:ℚ)

private def form_01000110011001 : CornerBilinear := cornerBilinearOf 0 shift_01000110011001 mixed_01000110011001

private theorem check_01000110011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000110011001) (cross:=mixed_01000110011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000110011001) (ps:=profiles) box_01000110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw160,pw72,pw125] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_0100011001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011001100 :=
  adaptiveCornerCheck_split box_0100011001100 false check_01000110011000 check_01000110011001

private def box_0100011001101 : RayRectangle := box_010001100110.half true true

private theorem check_0100011001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011001101 :=
  adaptiveCornerCheck_omitted (r:=box_0100011001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001100110 :=
  adaptiveCornerCheck_split box_010001100110 true check_0100011001100 check_0100011001101

private def box_010001100111 : RayRectangle := box_01000110011.half false true

private def pw239 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (404765/2097152:ℚ) (737326874854,737326874870) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1387805/2097152:ℚ) (5197732295821,5197732295846) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (2085603/2097152:ℚ) (9912856931069,9912856931073) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (316131/2097152:ℚ) (498352613010,498352613023) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw230,pw239,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (3428981/16777216:ℚ) (807386479579,807386479596) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (10769013/16777216:ℚ) (4952505752392,4952505752418) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (16493963/16777216:ℚ) (9733732179596,9733732179600) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2862475/16777216:ℚ) (606433748088,606433748102) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw183,pw239,![pw244,pw245,pw246,pw247]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw192.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010001100111 : Fin 3 → ℚ := ![(3720949/8388608:ℚ), (11877/32768:ℚ), (-167613/262144:ℚ)]

private def mixed_010001100111 : ℚ := (-7911/16384:ℚ)

private def form_010001100111 : CornerBilinear := cornerBilinearOf 0 shift_010001100111 mixed_010001100111

private theorem check_010001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001100111) (cross:=mixed_010001100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001100111) (ps:=profiles) box_010001100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt44 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw160,pw72,pw115] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_01000110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110011 :=
  adaptiveCornerCheck_split box_01000110011 false check_010001100110 check_010001100111

private theorem check_0100011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011001 :=
  adaptiveCornerCheck_split box_0100011001 true check_01000110010 check_01000110011

private theorem check_010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001100 :=
  adaptiveCornerCheck_split box_010001100 false check_0100011000 check_0100011001

private def box_010001101 : RayRectangle := box_01000110.half true true

private def box_0100011010 : RayRectangle := box_010001101.half false false

private theorem check_0100011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011010 :=
  adaptiveCornerCheck_omitted (r:=box_0100011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100011011 : RayRectangle := box_010001101.half false true

private def box_01000110110 : RayRectangle := box_0100011011.half false false

private theorem check_01000110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110110 :=
  adaptiveCornerCheck_omitted (r:=box_01000110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000110111 : RayRectangle := box_0100011011.half false true

private def box_010001101110 : RayRectangle := box_01000110111.half true false

private def box_0100011011100 : RayRectangle := box_010001101110.half false false

private theorem check_0100011011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011011100 :=
  adaptiveCornerCheck_omitted (r:=box_0100011011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5032896847427,5032896847453),
    (7816141442623,7816141442661),
    (7706736735661,7706736735700)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100011011101 : RayRectangle := box_010001101110.half false true

private def pw248 := cornerPower qLo qHi (41/64:ℚ) (4937128221282,4937128221309) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (6666413/33554432:ℚ) (771937080225,771937080241) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (21870765/33554432:ℚ) (5074319297952,5074319297978) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (33179475/33554432:ℚ) (9823466715771,9823466715775) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (5392211/33554432:ℚ) (551526897258,551526897272) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw248,pw239,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (7374313/33554432:ℚ) (905836427071,905836427088) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (21530089/33554432:ℚ) (4949613423677,4949613423703) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (33520151/33554432:ℚ) (9983812015837,9983812015840) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (4684311/33554432:ℚ) (441257352902,441257352914) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw248,pw253,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (1892375/8388608:ℚ) (944130816687,944130816705) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (5300247/8388608:ℚ) (4830235637041,4830235637068) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (8331241/8388608:ℚ) (9891826504056,9891826504059) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1253353/8388608:ℚ) (491392829441,491392829454) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw183,pw253,![pw258,pw259,pw260,pw261]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-41/64:ℚ) (-5/8:ℚ) pw192.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-41/64:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw192 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw125.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100011011101 : Fin 3 → ℚ := ![(3699821/8388608:ℚ), (92423/262144:ℚ), (-166385/262144:ℚ)]

private def mixed_0100011011101 : ℚ := (-1819/4096:ℚ)

private def form_0100011011101 : CornerBilinear := cornerBilinearOf 0 shift_0100011011101 mixed_0100011011101

private theorem check_0100011011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100011011101) (cross:=mixed_0100011011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100011011101) (ps:=profiles) box_0100011011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw31,pw72,pw125] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_010001101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001101110 :=
  adaptiveCornerCheck_split box_010001101110 false check_0100011011100 check_0100011011101

private def box_010001101111 : RayRectangle := box_01000110111.half true true

private theorem check_010001101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001101111 :=
  adaptiveCornerCheck_omitted (r:=box_010001101111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (3376097236044,3376097236114),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110111 :=
  adaptiveCornerCheck_split box_01000110111 true check_010001101110 check_010001101111

private theorem check_0100011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011011 :=
  adaptiveCornerCheck_split box_0100011011 false check_01000110110 check_01000110111

private theorem check_010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001101 :=
  adaptiveCornerCheck_split box_010001101 false check_0100011010 check_0100011011

private theorem check_01000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000110 :=
  adaptiveCornerCheck_split box_01000110 true check_010001100 check_010001101

private def box_01000111 : RayRectangle := box_0100011.half false true

private def box_010001110 : RayRectangle := box_01000111.half true false

private def pw262 := cornerPower qLo qHi (8636323/33554432:ℚ) (1163562709200,1163562709219) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (19122083/33554432:ℚ) (4101369240739,4101369240766) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (31209565/33554432:ℚ) (8915252146972,8915252146982) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (8140893/33554432:ℚ) (1059557867745,1059557867764) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw239,![pw262,pw263,pw264,pw265]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw266 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_010001110 : Fin 3 → ℚ := ![(7975569/16777216:ℚ), (978515/2097152:ℚ), (-158433/131072:ℚ)]

private def mixed_010001110 : ℚ := (-54977/32768:ℚ)

private def form_010001110 : CornerBilinear := cornerBilinearOf 0 shift_010001110 mixed_010001110

private theorem check_010001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001110) (cross:=mixed_010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001110) (ps:=profiles) box_010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt50 pt39 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw266,pw160,pw72,pw49] (by decide +kernel) (gx:=gap24Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_010001111 : RayRectangle := box_01000111.half true true

private def box_0100011110 : RayRectangle := box_010001111.half false false

private def box_01000111100 : RayRectangle := box_0100011110.half false false

private def box_010001111000 : RayRectangle := box_01000111100.half true false

private def pw267 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1811287/8388608:ℚ) (880818230099,880818230117) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5219159/8388608:ℚ) (4713636332245,4713636332272) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (8150185/8388608:ℚ) (9553277927891,9553277927897) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (1596585/8388608:ℚ) (721170439952,721170439967) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw267,pw239,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (3981895/16777216:ℚ) (1023257006628,1023257006647) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (10273351/16777216:ℚ) (4596112739416,4596112739443) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (16465337/16777216:ℚ) (9706970493511,9706970493516) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2833849/16777216:ℚ) (596849734909,596849734923) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw267,pw253,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw276.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw276 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010001111000 : Fin 3 → ℚ := ![(3648621/8388608:ℚ), (89863/262144:ℚ), (-164665/262144:ℚ)]

private def mixed_010001111000 : ℚ := (-111/256:ℚ)

private def form_010001111000 : CornerBilinear := cornerBilinearOf 0 shift_010001111000 mixed_010001111000

private theorem check_010001111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001111000) (cross:=mixed_010001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001111000) (ps:=profiles) box_010001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw31,pw72,pw115] (by decide +kernel) (gx:=gap35Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_010001111001 : RayRectangle := box_01000111100.half true true

private theorem check_010001111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001111001 :=
  adaptiveCornerCheck_omitted (r:=box_010001111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000111100 :=
  adaptiveCornerCheck_split box_01000111100 true check_010001111000 check_010001111001

private def box_01000111101 : RayRectangle := box_0100011110.half false true

private def pw277 := cornerPower qLo qHi (4345647/16777216:ℚ) (1175323068732,1175323068752) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (10112815/16777216:ℚ) (4482800669589,4482800669617) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (16625873/16777216:ℚ) (9857402261040,9857402261044) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (2470097/16777216:ℚ) (480067015657,480067015670) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw267,pw13,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (7637723/33554432:ℚ) (957653307717,957653307735) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (20220635/33554432:ℚ) (4481046100469,4481046100496) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (32208165/33554432:ℚ) (9371587637784,9371587637791) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (7042341/33554432:ℚ) (842060648909,842060648926) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw281,pw239,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (4548621/16777216:ℚ) (1263512748152,1263512748172) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (9791501/16777216:ℚ) (4259158792488,4259158792516) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (16422899/16777216:ℚ) (9667346398693,9667346398698) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (2791411/16777216:ℚ) (582745425609,582745425623) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw281,pw13,![pw286,pw287,pw288,pw289]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw84.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw125.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000111101 : Fin 3 → ℚ := ![(3586921/8388608:ℚ), (21479/65536:ℚ), (-651657/1048576:ℚ)]

private def mixed_01000111101 : ℚ := (-13373/32768:ℚ)

private def form_01000111101 : CornerBilinear := cornerBilinearOf 0 shift_01000111101 mixed_01000111101

private theorem check_01000111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000111101) (cross:=mixed_01000111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000111101) (ps:=profiles) box_01000111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw266,pw192,pw72,pw115] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_0100011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011110 :=
  adaptiveCornerCheck_split box_0100011110 false check_01000111100 check_01000111101

private def box_0100011111 : RayRectangle := box_010001111.half false true

private def pw290 := cornerPower qLo qHi (4962025/16777216:ℚ) (1450301302400,1450301302422) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (9156329/16777216:ℚ) (3829633635923,3829633635950) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (16009495/16777216:ℚ) (9284494767922,9284494767929) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (3426583/16777216:ℚ) (806491741924,806491741941) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw290,pw291,pw292,pw293]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100011111 : Fin 3 → ℚ := ![(-53867/8388608:ℚ), (-58175/131072:ℚ), (1135185/1048576:ℚ)]

private def mixed_0100011111 : ℚ := (10737/4096:ℚ)

private def form_0100011111 : CornerBilinear := cornerBilinearOf 0 shift_0100011111 mixed_0100011111

private theorem check_0100011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100011111) (cross:=mixed_0100011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100011111) (ps:=profiles) box_0100011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw192,pw72,pw27] (by decide +kernel) (gx:=gap38Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_010001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001111 :=
  adaptiveCornerCheck_split box_010001111 false check_0100011110 check_0100011111

private theorem check_01000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000111 :=
  adaptiveCornerCheck_split box_01000111 true check_010001110 check_010001111

private theorem check_0100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100011 :=
  adaptiveCornerCheck_split box_0100011 false check_01000110 check_01000111

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_split box_010001 true check_0100010 check_0100011

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private def box_0100100 : RayRectangle := box_010010.half true false

private theorem check_0100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100 :=
  adaptiveCornerCheck_omitted (r:=box_0100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100101 : RayRectangle := box_010010.half true true

private theorem check_0100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101 :=
  adaptiveCornerCheck_omitted (r:=box_0100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_split box_010010 true check_0100100 check_0100101

private def box_010011 : RayRectangle := box_01001.half false true

private def box_0100110 : RayRectangle := box_010011.half false false

private def box_01001100 : RayRectangle := box_0100110.half true false

private theorem check_01001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001100 :=
  adaptiveCornerCheck_omitted (r:=box_01001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001101 : RayRectangle := box_0100110.half true true

private theorem check_01001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001101 :=
  adaptiveCornerCheck_omitted (r:=box_01001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100110 :=
  adaptiveCornerCheck_split box_0100110 true check_01001100 check_01001101

private def box_0100111 : RayRectangle := box_010011.half false true

private def box_01001110 : RayRectangle := box_0100111.half true false

private def box_010011100 : RayRectangle := box_01001110.half false false

private def box_0100111000 : RayRectangle := box_010011100.half true false

private theorem check_0100111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100111000 :=
  adaptiveCornerCheck_omitted (r:=box_0100111000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100111001 : RayRectangle := box_010011100.half true true

private theorem check_0100111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100111001 :=
  adaptiveCornerCheck_omitted (r:=box_0100111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011100 :=
  adaptiveCornerCheck_split box_010011100 true check_0100111000 check_0100111001

private def box_010011101 : RayRectangle := box_01001110.half false true

private def box_0100111010 : RayRectangle := box_010011101.half true false

private def pw294 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (10587975/33554432:ℚ) (1607065820431,1607065820454) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (18976583/33554432:ℚ) (4052016981564,4052016981592) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (33452217/33554432:ℚ) (9951761204631,9951761204634) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (4092089/33554432:ℚ) (356166957124,356166957135) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw281,pw294,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (11437935/33554432:ℚ) (1816288919168,1816288919192) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (17729391/33554432:ℚ) (3638115752082,3638115752109) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (32602257/33554432:ℚ) (9553982516207,9553982516213) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (5339281/33554432:ℚ) (542970905680,542970905694) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw3,pw294,![pw299,pw300,pw301,pw302]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw27.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100111010 : Fin 3 → ℚ := ![(3517553/8388608:ℚ), (39297/131072:ℚ), (-650525/1048576:ℚ)]

private def mixed_0100111010 : ℚ := (-1447/4096:ℚ)

private def form_0100111010 : CornerBilinear := cornerBilinearOf 0 shift_0100111010 mixed_0100111010

private theorem check_0100111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100111010) (cross:=mixed_0100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100111010) (ps:=profiles) box_0100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw276,pw72,pw115] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0100111011 : RayRectangle := box_010011101.half true true

private theorem check_0100111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100111011 :=
  adaptiveCornerCheck_omitted (r:=box_0100111011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011101 :=
  adaptiveCornerCheck_split box_010011101 true check_0100111010 check_0100111011

private theorem check_01001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001110 :=
  adaptiveCornerCheck_split box_01001110 false check_010011100 check_010011101

private def box_01001111 : RayRectangle := box_0100111.half true true

private theorem check_01001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001111 :=
  adaptiveCornerCheck_omitted (r:=box_01001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100111 :=
  adaptiveCornerCheck_split box_0100111 true check_01001110 check_01001111

private theorem check_010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_split box_010011 false check_0100110 check_0100111

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_omitted (r:=box_0101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101001 : RayRectangle := box_010100.half false true

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_omitted (r:=box_0101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def pw303 := cornerPower qLo qHi (11029303/16777216:ℚ) (5143567978546,5143567978572) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15223607/16777216:ℚ) (8572566968703,8572566968715) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (18330825/16777216:ℚ) (11506970788397,11506970788411) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw303,pw304,pw305,pw303]⟩

private def pw306 := cornerPower qLo qHi (28984249/33554432:ℚ) (7928949626712,7928949626727) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (38124615/33554432:ℚ) (12243201774101,12243201774121) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw306,pw306,pw307,pw306]⟩

private def pw308 := cornerPower qLo qHi (23693747/33554432:ℚ) (5760850131590,5760850131614) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (27888051/33554432:ℚ) (7458941896409,7458941896426) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (35026509/33554432:ℚ) (10704212864907,10704212864915) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (19499443/33554432:ℚ) (4230390496822,4230390496849) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw61,pw35,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (15341731/16777216:ℚ) (8678232634668,8678232634679) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (13244579/16777216:ℚ) (6874692797290,6874692797310) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (18212701/16777216:ℚ) (11389665904689,11389665904702) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw312,pw313,pw314,pw313]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw94.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw315 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0101010 : Fin 3 → ℚ := ![(3952139/16777216:ℚ), (654227/2097152:ℚ), (-3243915/4194304:ℚ)]

private def mixed_0101010 : ℚ := (-8009/65536:ℚ)

private def form_0101010 : CornerBilinear := cornerBilinearOf 0 shift_0101010 mixed_0101010

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010) (cross:=mixed_0101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010) (ps:=profiles) box_0101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw48,pw315,pw94] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0101011 : RayRectangle := box_010101.half false true

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_omitted (r:=box_0101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_omitted (r:=box_010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_omitted (r:=box_010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def pw316 := cornerPower qLo qHi (10566169/33554432:ℚ) (1601823132606,1601823132629) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (14760473/33554432:ℚ) (2720969860969,2720969860996) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (27182567/33554432:ℚ) (7162097714659,7162097714678) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (14599655/33554432:ℚ) (2674132884031,2674132884057) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw316,pw317,pw318,pw319]⟩

private def gap42Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw320 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0110000 : Fin 3 → ℚ := ![(1522623/4194304:ℚ), (1074269/4194304:ℚ), (-1148547/2097152:ℚ)]

private def mixed_0110000 : ℚ := (-246219/524288:ℚ)

private def form_0110000 : CornerBilinear := cornerBilinearOf 0 shift_0110000 mixed_0110000

private theorem check_0110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110000) (cross:=mixed_0110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110000) (ps:=profiles) box_0110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt39 pt18 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw31,pw48,pw320] (by decide +kernel) (gx:=gap1Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_0110001 : RayRectangle := box_011000.half true true

private def pw321 := cornerPower qLo qHi (13668481/33554432:ℚ) (2408893774838,2408893774864) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (28274559/33554432:ℚ) (7623451054975,7623451054992) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (11497343/33554432:ℚ) (1831263683968,1831263683992) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw321,pw321,pw322,pw323]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw324 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_0110001 : Fin 3 → ℚ := ![(3162641/8388608:ℚ), (1206227/4194304:ℚ), (-1383337/2097152:ℚ)]

private def mixed_0110001 : ℚ := (-378177/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 0 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt60 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw324,pw276,pw60,pw324] (by decide +kernel) (gx:=gap1Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def box_01100100 : RayRectangle := box_0110010.half true false

private def pw325 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (6488347/16777216:ℚ) (2218538320184,2218538320210) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (8585499/16777216:ℚ) (3458185293440,3458185293467) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (16580325/16777216:ℚ) (9814634347601,9814634347605) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1900261/16777216:ℚ) (316791445266,316791445276) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw325,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (11848969/33554432:ℚ) (1920821759398,1920821759422) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (16043273/33554432:ℚ) (3105187305808,3105187305836) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (30094071/33554432:ℚ) (8415510888696,8415510888709) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (9122551/33554432:ℚ) (1269088673655,1269088673675) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw325,pw13,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (14774531/33554432:ℚ) (2725078395412,2725078395438) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (31362813/33554432:ℚ) (8984735788639,8984735788648) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (6196989/33554432:ℚ) (687575478375,687575478390) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw325,pw325,![pw334,pw334,pw335,pw336]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw145.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw337 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_01100100 : Fin 3 → ℚ := ![(2121061/8388608:ℚ), (-81931/2097152:ℚ), (-111791/524288:ℚ)]

private def mixed_01100100 : ℚ := (63541/131072:ℚ)

private def form_01100100 : CornerBilinear := cornerBilinearOf 0 shift_01100100 mixed_01100100

private theorem check_01100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100100) (cross:=mixed_01100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100100) (ps:=profiles) box_01100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw337,pw84,pw72,pw266] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_01100101 : RayRectangle := box_0110010.half true true

private def box_011001010 : RayRectangle := box_01100101.half false false

private theorem check_011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011001010 :=
  adaptiveCornerCheck_omitted (r:=box_011001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011001011 : RayRectangle := box_01100101.half false true

private def pw338 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (6933115/16777216:ℚ) (2464364120170,2464364120197) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (7981691/16777216:ℚ) (3080714811284,3080714811311) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16135557/16777216:ℚ) (9400634761632,9400634761639) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (2504069/16777216:ℚ) (490573759723,490573759736) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw338,pw325,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower qLo qHi (2130553/4194304:ℚ) (3417869249210,3417869249238) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1868409/4194304:ℚ) (2775749448337,2775749448364) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (4160903/4194304:ℚ) (9874077099386,9874077099390) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (228743/4194304:ℚ) (99471280237,99471280244) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw338,pw3,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (8994695/16777216:ℚ) (3723039354951,3723039354978) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (6897543/16777216:ℚ) (2444353936595,2444353936621) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (16171129/16777216:ℚ) (9433503296734,9433503296741) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1491065/16777216:ℚ) (215700155466,215700155474) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw325,pw3,![pw347,pw348,pw349,pw350]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw145.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw145.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001011 : Fin 3 → ℚ := ![(3428713/8388608:ℚ), (125135/524288:ℚ), (-1337697/2097152:ℚ)]

private def mixed_011001011 : ℚ := (-36665/131072:ℚ)

private def form_011001011 : CornerBilinear := cornerBilinearOf 0 shift_011001011 mixed_011001011

private theorem check_011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001011) (cross:=mixed_011001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001011) (ps:=profiles) box_011001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw14,pw72,pw125] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_01100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100101 :=
  adaptiveCornerCheck_split box_01100101 false check_011001010 check_011001011

private theorem check_0110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_split box_0110010 true check_01100100 check_01100101

private def box_0110011 : RayRectangle := box_011001.half false true

private def pw351 := cornerPower qLo qHi (19936859/33554432:ℚ) (4381782625029,4381782625056) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (11548251/33554432:ℚ) (1844131953468,1844131953492) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (30394789/33554432:ℚ) (8549183876729,8549183876741) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (5228965/33554432:ℚ) (525297865477,525297865490) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw351,pw352,pw353,pw354]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110011 : Fin 3 → ℚ := ![(5994003/16777216:ℚ), (405597/2097152:ℚ), (-582497/1048576:ℚ)]

private def mixed_0110011 : ℚ := (-127957/524288:ℚ)

private def form_0110011 : CornerBilinear := cornerBilinearOf 0 shift_0110011 mixed_0110011

private theorem check_0110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011) (cross:=mixed_0110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011) (ps:=profiles) box_0110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt74 pt68 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw14,pw60,pw28] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def pw355 := cornerPower qLo qHi (17549475/33554432:ℚ) (3579774100552,3579774100580) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (9160867/33554432:ℚ) (1277547453117,1277547453137) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (24393565/33554432:ℚ) (6032855530343,6032855530366) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (16004957/33554432:ℚ) (3093441294619,3093441294646) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw355,pw356,pw357,pw358]⟩

private def gap50Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010 : Fin 3 → ℚ := ![(1427925/4194304:ℚ), (695477/4194304:ℚ), (-2289655/4194304:ℚ)]

private def mixed_011010 : ℚ := (-382167/1048576:ℚ)

private def form_011010 : CornerBilinear := cornerBilinearOf 0 shift_011010 mixed_011010

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010) (cross:=mixed_011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010) (ps:=profiles) box_011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt68 pt19 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw320,pw14,pw17,pw160] (by decide +kernel) (gx:=gap8Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_011011 : RayRectangle := box_01101.half true true

private def pw359 := cornerPower qLo qHi (12046539/16777216:ℚ) (5915494987334,5915494987358) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (3657931/16777216:ℚ) (894482919584,894482919601) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (13119285/16777216:ℚ) (6771900750046,6771900750067) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (4730677/16777216:ℚ) (1344599689797,1344599689818) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw62,pw3,![pw359,pw360,pw361,pw362]⟩

private def shift_011011 : Fin 3 → ℚ := ![(360709/1048576:ℚ), (588535/4194304:ℚ), (-2349299/4194304:ℚ)]

private def mixed_011011 : ℚ := (-275225/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw324,pw30,pw14] (by decide +kernel) (gx:=gap8Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def box_0111000 : RayRectangle := box_011100.half false false

private theorem check_0111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_omitted (r:=box_0111000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half false false

private def box_0111100 : RayRectangle := box_011110.half true false

private def pw363 := cornerPower qLo qHi (1667321/2097152:ℚ) (6952176568640,6952176568660) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (618745/2097152:ℚ) (1444716130549,1444716130570) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2002695/2097152:ℚ) (9295587094990,9295587094997) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (94457/2097152:ℚ) (73453620669,73453620674) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw363,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (5491911/8388608:ℚ) (5109991047541,5109991047567) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2346183/8388608:ℚ) (1327381752342,1327381752363) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (7091001/8388608:ℚ) (7661709939644,7661709939661) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1848121/8388608:ℚ) (909376716851,909376716868) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (28839939/33554432:ℚ) (7866470393522,7866470393538) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (7868419/33554432:ℚ) (1003902866930,1003902866949) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (29880317/33554432:ℚ) (8320968029723,8320968029736) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (520189/33554432:ℚ) (13547829595,13547829599) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw26,pw35,![pw371,pw372,pw373,pw374]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111100 : Fin 3 → ℚ := ![(6787413/16777216:ℚ), (330403/2097152:ℚ), (-2810009/4194304:ℚ)]

private def mixed_0111100 : ℚ := (-66009/262144:ℚ)

private def form_0111100 : CornerBilinear := cornerBilinearOf 0 shift_0111100 mixed_0111100

private theorem check_0111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111100) (cross:=mixed_0111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111100) (ps:=profiles) box_0111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw145,pw60,pw27] (by decide +kernel) (gx:=gap3Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_0111101 : RayRectangle := box_011110.half true true

private theorem check_0111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111101 :=
  adaptiveCornerCheck_omitted (r:=box_0111101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011110 :=
  adaptiveCornerCheck_split box_011110 true check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half false true

private def pw375 := cornerPower qLo qHi (35880387/33554432:ℚ) (11120744510872,11120744510883) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (6520259/33554432:ℚ) (745285865655,745285865671) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (31228477/33554432:ℚ) (8923816199542,8923816199552) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw375,pw376,pw377,pw376]⟩

private def pw378 := cornerPower qLo qHi (9569315/8388608:ℚ) (12320987358107,12320987358128) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (1180707/8388608:ℚ) (447021827067,447021827079) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (7207901/8388608:ℚ) (7862867317240,7862867317255) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw62,pw0,![pw378,pw379,pw380,pw379]⟩

private def gap52Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011111 : Fin 3 → ℚ := ![(214635/524288:ℚ), (243157/2097152:ℚ), (-2897787/4194304:ℚ)]

private def mixed_011111 : ℚ := (-271439/1048576:ℚ)

private def form_011111 : CornerBilinear := cornerBilinearOf 0 shift_011111 mixed_011111

private theorem check_011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011111) (cross:=mixed_011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011111) (ps:=profiles) box_011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw315,pw266,pw48,pw49] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_split box_01111 false check_011110 check_011111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def pw381 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw381,pw381,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (7616005/8388608:ℚ) (8580067927496,8580067927507) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (772603/8388608:ℚ) (228244975409,228244975418) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (9161211/8388608:ℚ) (11498611407424,11498611407438) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw62,![pw383,pw384,pw384,pw385]⟩

private def gap54Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap54 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap55 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw386 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(1427925/4194304:ℚ), (-327661/2097152:ℚ), (-3049869/8388608:ℚ)]

private def mixed_10 : ℚ := (-7561061/16777216:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 0 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw31,pw160,pw386] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def pw387 := cornerPower qLo qHi (9708633/16777216:ℚ) (4202168251239,4202168251266) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1320025/16777216:ℚ) (177821015958,177821015966) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (7068583/16777216:ℚ) (2541118016248,2541118016274) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (15457191/16777216:ℚ) (8781976252150,8781976252160) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw62,![pw387,pw388,pw389,pw390]⟩

private def pw391 := cornerPower qLo qHi (34280627/33554432:ℚ) (10345187167407,10345187167412) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (726195/33554432:ℚ) (22988903376,22988903380) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (16051021/33554432:ℚ) (3107564500591,3107564500619) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw391,pw392,pw393,pw393]⟩

private def gap56Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap56 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw394 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(1427925/4194304:ℚ), (18429/4194304:ℚ), (-2319477/4194304:ℚ)]

private def mixed_1100 : ℚ := (-1835799/4194304:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 0 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt77 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw28,pw95,pw48] (by decide +kernel) (gx:=gap56Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half true true

private def pw395 := cornerPower qLo qHi (25119843/16777216:ℚ) (18960038320480,18960038320564) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (45981/16777216:ℚ) (869164192,869164195) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (8434589/16777216:ℚ) (3362338904645,3362338904672) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw395,pw396,pw397,pw396]⟩

private def pw398 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(214635/524288:ℚ), (-47/16384:ℚ), (-2897787/4194304:ℚ)]

private def mixed_1101 : ℚ := (-1774877/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 0 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt82 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw398,pw115,pw94,pw14] (by decide +kernel) (gx:=gap56Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw399 := cornerPower qLo qHi (60396989/33554432:ℚ) (25385521003254,25385521003416) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (6711875/33554432:ℚ) (780297378663,780297378679) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw399,pw400,pw400,pw400]⟩

private def pw401 := cornerPower (2-qHi) (2-qLo) (16/29:ℚ) (7812768185249,7812768185302) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(525419/1048576:ℚ), (-1329073/4194304:ℚ), (-14934655/16777216:ℚ)]

private def mixed_111 : ℚ := (889451/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 0 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw401,pw115,pw320,pw59] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(13/60:ℚ), (47/120:ℚ), (47/120:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/4000:ℚ), (1551/4000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)], ![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (229/600:ℚ), (23/50:ℚ), (0:ℚ)], ![(627/4000:ℚ), (7557/20000:ℚ), (2277/5000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ)], ![(1624161241/4194304000:ℚ), (3269333597/8388608000:ℚ), (1870951921/8388608000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8315614053/20971520000:ℚ), (7978526007/20971520000:ℚ), (233868997/1048576000:ℚ)], ![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)], ![(1742709729/4194304000:ℚ), (1758339339/4194304000:ℚ), (173313733/1048576000:ℚ)], ![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ)], ![(19053438441/41943040000:ℚ), (7978526207/20971520000:ℚ), (1386509829/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox011Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(13/60:ℚ), (47/120:ℚ), (47/120:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/4000:ℚ), (1551/4000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (101/240:ℚ), (101/240:ℚ), (0:ℚ)], ![(627/4000:ℚ), (3333/8000:ℚ), (3333/8000:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (229/600:ℚ), (23/50:ℚ), (0:ℚ)], ![(627/4000:ℚ), (7557/20000:ℚ), (2277/5000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(47/120:ℚ), (47/120:ℚ), (13/60:ℚ)], ![(1624161241/4194304000:ℚ), (3269333597/8388608000:ℚ), (1870951921/8388608000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8315614053/20971520000:ℚ), (7978526007/20971520000:ℚ), (233868997/1048576000:ℚ)], ![(101/240:ℚ), (101/240:ℚ), (19/120:ℚ)], ![(1742709729/4194304000:ℚ), (1758339339/4194304000:ℚ), (173313733/1048576000:ℚ)], ![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ)], ![(19053438441/41943040000:ℚ), (7978526207/20971520000:ℚ), (1386509829/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox011Ray0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

