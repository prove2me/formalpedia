-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g1_rational480pack4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:10:00.257189+00:00
-- url     : https://prove2.me/submissions/27aa364a-1956-4fec-ab67-5178bd941d50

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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin4P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def box_110000000010010011 : RayRectangle := ⟨⟨(9/256:ℚ),(5/128:ℚ)⟩,⟨(3/256:ℚ),(1/64:ℚ)⟩⟩

private def box_1100000000100100110 : RayRectangle := box_110000000010010011.half true false

private def box_11000000001001001100 : RayRectangle := box_1100000000100100110.half false false

private def box_110000000010010011000 : RayRectangle := box_11000000001001001100.half true false

private def box_1100000000100100110000 : RayRectangle := box_110000000010010011000.half false false

private def pw0 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33520671/33554432:ℚ) (9984057495057,9984057495060) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (426977/33554432:ℚ) (9907146817,9907146821) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1213409/33554432:ℚ) (51867094091,51867094096) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (31947807/33554432:ℚ) (9251801121892,9251801121899) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33538413/33554432:ℚ) (9992434391709,9992434391712) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (442003/33554432:ℚ) (10465401671,10465401674) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1195667/33554432:ℚ) (50670239984,50670239989) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (31932781/33554432:ℚ) (9244905271007,9244905271015) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (37/1024:ℚ) (51799835314,51799835319) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (33534795/33554432:ℚ) (9990725940235,9990725940238) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (412853/33554432:ℚ) (9392772934,9392772937) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1232053/33554432:ℚ) (53135873191,53135873195) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (31929163/33554432:ℚ) (9243245153289,9243245153297) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (16776349/16777216:ℚ) (9999180947709,9999180947712) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (213859/16777216:ℚ) (9934411575,9934411579) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (607075/16777216:ℚ) (51917305160,51917305164) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (15957149/16777216:ℚ) (9236425509387,9236425509395) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (37/1024:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((37/1024:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_1100000000100100110000 : Fin 3 → ℚ := ![(131/512:ℚ), (2219/8192:ℚ), (-16091639/16777216:ℚ)]

private def mixed_1100000000100100110000 : ℚ := (-161/16:ℚ)

private def form_1100000000100100110000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110000 mixed_1100000000100100110000

private theorem check_1100000000100100110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110000) (cross:=mixed_1100000000100100110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110000) (ps:=profiles) box_1100000000100100110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001 : RayRectangle := box_110000000010010011000.half false true

private def box_11000000001001001100010 : RayRectangle := box_1100000000100100110001.half true false

private def box_110000000010010011000100 : RayRectangle := box_11000000001001001100010.half false false

private def pw27 := cornerPower qLo qHi (25/2048:ℚ) (9275742631,9275742635) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (33543767/33554432:ℚ) (9994962795496,9994962795499) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (420265/33554432:ℚ) (9661444480,9661444484) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (1223081/33554432:ℚ) (52523889619,52523889624) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (31921751/33554432:ℚ) (9239844503955,9239844503963) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw11,pw27,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (75/2048:ℚ) (52913682503,52913682507) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (33541797/33554432:ℚ) (9994032443901,9994032443904) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (405851/33554432:ℚ) (9141541087,9141541090) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1241435/33554432:ℚ) (53778617194,53778617199) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (31919781/33554432:ℚ) (9238940739335,9238940739343) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw32,pw1,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (16775405/16777216:ℚ) (9998289181907,9998289181910) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (206611/16777216:ℚ) (9406082296,9406082299) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (616211/16777216:ℚ) (53161098809,53161098814) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (15956205/16777216:ℚ) (9235559481049,9235559481057) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw32,pw27,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (1024/37:ℚ) (39675722509463,39675722510870) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (75/2048:ℚ) pw42.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((75/2048:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (25/2048:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((25/2048:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000100 : Fin 3 → ℚ := ![(1087/4096:ℚ), (1127/4096:ℚ), (-16096919/16777216:ℚ)]

private def mixed_110000000010010011000100 : ℚ := (-41/4:ℚ)

private def form_110000000010010011000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000100 mixed_110000000010010011000100

private theorem check_110000000010010011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000100) (cross:=mixed_110000000010010011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000100) (ps:=profiles) box_110000000010010011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_110000000010010011000101 : RayRectangle := box_11000000001001001100010.half false true

private def box_1100000000100100110001010 : RayRectangle := box_110000000010010011000101.half true false

private def pw43 := cornerPower qLo qHi (49/4096:ℚ) (8983433329,8983433332) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33546309/33554432:ℚ) (9996163326866,9996163326869) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (409531/33554432:ℚ) (9273266148,9273266151) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1236923/33554432:ℚ) (53469152161,53469152166) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (31916101/33554432:ℚ) (9237252576078,9237252576085) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw32,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (19/512:ℚ) (54036251293,54036251298) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33548759/33554432:ℚ) (9997320458997,9997320459000) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (398889/33554432:ℚ) (8894245635,8894245638) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1250857/33554432:ℚ) (54426967493,54426967498) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (31910359/33554432:ℚ) (9234618718339,9234618718347) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw48,pw1,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (33553291/33554432:ℚ) (9999461047580,9999461047583) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (402549/33554432:ℚ) (9023939550,9023939554) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1246325/33554432:ℚ) (54114751840,54114751845) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31906699/33554432:ℚ) (9232940019515,9232940019523) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw48,pw43,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower (2-qHi) (2-qLo) (2048/75:ℚ) (39455301365572,39455301366966) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (75/2048:ℚ) (19/512:ℚ) pw57.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((75/2048:ℚ):ℝ) ((19/512:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(75/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (49/4096:ℚ) pw22.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((49/4096:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001010 : Fin 3 → ℚ := ![(1095/4096:ℚ), (271/1024:ℚ), (-16097855/16777216:ℚ)]

private def mixed_1100000000100100110001010 : ℚ := (-10:ℚ)

private def form_1100000000100100110001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001010 mixed_1100000000100100110001010

private theorem check_1100000000100100110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001010) (cross:=mixed_1100000000100100110001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001010) (ps:=profiles) box_1100000000100100110001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001011 : RayRectangle := box_110000000010010011000101.half true true

private def box_11000000001001001100010110 : RayRectangle := box_1100000000100100110001011.half false false

private def box_110000000010010011000101100 : RayRectangle := box_11000000001001001100010110.half true false

private def pw59 := cornerPower qLo qHi (99/8192:ℚ) (9129156183,9129156187) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (33548561/33554432:ℚ) (9997226941993,9997226941996) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (411375/33554432:ℚ) (9339533111,9339533114) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1234671/33554432:ℚ) (53314940709,53314940714) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (31914257/33554432:ℚ) (9236406702309,9236406702317) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw32,pw59,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (151/4096:ℚ) (53473879707,53473879712) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33549805/33554432:ℚ) (9997814498630,9997814498633) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (406035/33554432:ℚ) (9148110812,9148110815) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1241619/33554432:ℚ) (53791251206,53791251211) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (31911405/33554432:ℚ) (9235098498315,9235098498323) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw64,pw43,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (16776031/16777216:ℚ) (9998880540272,9998880540275) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (203937/16777216:ℚ) (9213868000,9213868003) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (619681/16777216:ℚ) (53636354270,53636354275) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (15954783/16777216:ℚ) (9234254990702,9234254990710) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw64,pw59,![pw69,pw70,pw71,pw72]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (75/2048:ℚ) (151/4096:ℚ) pw57.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((75/2048:ℚ):ℝ) ((151/4096:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(75/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (4096/49:ℚ) (62772595336631,62772595339597) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (49/4096:ℚ) (99/8192:ℚ) pw74.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((49/4096:ℚ):ℝ) ((99/8192:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(49/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000101100 : Fin 3 → ℚ := ![(545/2048:ℚ), (273/1024:ℚ), (-16097497/16777216:ℚ)]

private def mixed_110000000010010011000101100 : ℚ := (-10:ℚ)

private def form_110000000010010011000101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000101100 mixed_110000000010010011000101100

private theorem check_110000000010010011000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000101100) (cross:=mixed_110000000010010011000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000101100) (ps:=profiles) box_110000000010010011000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_110000000010010011000101101 : RayRectangle := box_11000000001001001100010110.half true true

private def box_1100000000100100110001011010 : RayRectangle := box_110000000010010011000101101.half false false

private def pw75 := cornerPower qLo qHi (301/8192:ℚ) (53193508933,53193508938) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (4193789/4194304:ℚ) (9998053964676,9998053964679) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (51203/4194304:ℚ) (9276604074,9276604078) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (154627/4194304:ℚ) (53475524107,53475524112) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (3988989/4194304:ℚ) (9235331052722,9235331052730) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw75,pw59,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (8388141/8388608:ℚ) (9999117654041,9999117654044) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (102867/8388608:ℚ) (9342879820,9342879823) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (308691/8388608:ℚ) (53321305867,53321305872) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (7977517/8388608:ℚ) (9234485243901,9234485243909) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw75,pw27,![pw80,pw81,pw82,pw83]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (75/2048:ℚ) (301/8192:ℚ) pw57.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((75/2048:ℚ):ℝ) ((301/8192:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(75/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (8192/99:ℚ) (62508652263602,62508652266548) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (99/8192:ℚ) (25/2048:ℚ) pw84.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((99/8192:ℚ):ℝ) ((25/2048:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(99/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001011010 : Fin 3 → ℚ := ![(297/1024:ℚ), (699/2048:ℚ), (-8056247/8388608:ℚ)]

private def mixed_1100000000100100110001011010 : ℚ := (-12:ℚ)

private def form_1100000000100100110001011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001011010 mixed_1100000000100100110001011010

private theorem check_1100000000100100110001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001011010) (cross:=mixed_1100000000100100110001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001011010) (ps:=profiles) box_1100000000100100110001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt6 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001011011 : RayRectangle := box_110000000010010011000101101.half false true

private theorem check_1100000000100100110001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110001011011) (main:=2) ![⟨(53333626324,53333626329),
    (1447711711602,1447711711656),
    (1450523253551,1450523253605)⟩,⟨(9202341684,9202341687),
    (755414620860,755414620898),
    (759868836481,759868836519)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9709952718505,9709952718513),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101101 :=
  adaptiveCornerCheck_split box_110000000010010011000101101 false check_1100000000100100110001011010 check_1100000000100100110001011011

private theorem check_11000000001001001100010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010110 :=
  adaptiveCornerCheck_split box_11000000001001001100010110 true check_110000000010010011000101100 check_110000000010010011000101101

private def box_11000000001001001100010111 : RayRectangle := box_1100000000100100110001011.half false true

private theorem check_11000000001001001100010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100010111) (main:=2) ![⟨(53754794076,53754794080),
    (1450523253551,1450523253605),
    (1456134771730,1456134771784)⟩,⟨(9129156183,9129156187),
    (750941692258,750941692296),
    (759868836481,759868836519)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9708494371681,9708494371689),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001011 :=
  adaptiveCornerCheck_split box_1100000000100100110001011 false check_11000000001001001100010110 check_11000000001001001100010111

private theorem check_110000000010010011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000101 :=
  adaptiveCornerCheck_split box_110000000010010011000101 true check_1100000000100100110001010 check_1100000000100100110001011

private theorem check_11000000001001001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100010 :=
  adaptiveCornerCheck_split box_11000000001001001100010 false check_110000000010010011000100 check_110000000010010011000101

private def box_11000000001001001100011 : RayRectangle := box_1100000000100100110001.half true true

private def box_110000000010010011000110 : RayRectangle := box_11000000001001001100011.half false false

private def box_1100000000100100110001100 : RayRectangle := box_110000000010010011000110.half true false

private def box_11000000001001001100011000 : RayRectangle := box_1100000000100100110001100.half false false

private def pw85 := cornerPower qLo qHi (51/4096:ℚ) (9571491980,9571491983) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33548237/33554432:ℚ) (9997073914864,9997073914867) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (423987/33554432:ℚ) (9797412362,9797412365) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1218611/33554432:ℚ) (52219966694,52219966699) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31918029/33554432:ℚ) (9238137012628,9238137012636) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw11,pw85,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (149/4096:ℚ) (52355665684,52355665689) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (33547293/33554432:ℚ) (9996628062974,9996628062977) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (416739/33554432:ℚ) (9533284666,9533284669) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1227747/33554432:ℚ) (52841832751,52841832756) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (31917085/33554432:ℚ) (9237703965101,9237703965109) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw90,pw27,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (16775887/16777216:ℚ) (9998744507812,9998744507815) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (210225/16777216:ℚ) (9668186119,9668186122) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (611633/16777216:ℚ) (52536482108,52536482113) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (15956687/16777216:ℚ) (9236001665502,9236001665510) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw90,pw85,![pw95,pw96,pw97,pw98]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (149/4096:ℚ) pw42.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((149/4096:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (2048/25:ℚ) (62248455084616,62248455087543) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (25/2048:ℚ) (51/4096:ℚ) pw99.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((25/2048:ℚ):ℝ) ((51/4096:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(25/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100011000 : Fin 3 → ℚ := ![(35/128:ℚ), (627/2048:ℚ), (-16102603/16777216:ℚ)]

private def mixed_11000000001001001100011000 : ℚ := (-11:ℚ)

private def form_11000000001001001100011000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100011000 mixed_11000000001001001100011000

private theorem check_11000000001001001100011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100011000) (cross:=mixed_11000000001001001100011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100011000) (ps:=profiles) box_11000000001001001100011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000000001001001100011001 : RayRectangle := box_1100000000100100110001100.half false true

private def box_110000000010010011000110010 : RayRectangle := box_11000000001001001100011001.half true false

private def pw100 := cornerPower qLo qHi (101/8192:ℚ) (9423189078,9423189082) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (33549535/33554432:ℚ) (9997686973196,9997686973199) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (418593/33554432:ℚ) (9600593416,9600593419) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1225505/33554432:ℚ) (52688973576,52688973581) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31915231/33554432:ℚ) (9236853488904,9236853488912) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw90,pw100,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (33553057/33554432:ℚ) (9999350518786,9999350518789) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (415071/33554432:ℚ) (9472878056,9472878059) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1230175/33554432:ℚ) (53007557635,53007557640) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (31910561/33554432:ℚ) (9234711371116,9234711371124) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw32,pw100,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (4096/149:ℚ) (39564988605574,39564988606975) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (149/4096:ℚ) (75/2048:ℚ) pw109.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((149/4096:ℚ):ℝ) ((75/2048:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(149/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (25/2048:ℚ) (101/8192:ℚ) pw99.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((25/2048:ℚ):ℝ) ((101/8192:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(25/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000110010 : Fin 3 → ℚ := ![(1079/4096:ℚ), (551/2048:ℚ), (-2012043/2097152:ℚ)]

private def mixed_110000000010010011000110010 : ℚ := (-10:ℚ)

private def form_110000000010010011000110010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000110010 mixed_110000000010010011000110010

private theorem check_110000000010010011000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000110010) (cross:=mixed_110000000010010011000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000110010) (ps:=profiles) box_110000000010010011000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt6 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110000000010010011000110011 : RayRectangle := box_11000000001001001100011001.half true true

private def box_1100000000100100110001100110 : RayRectangle := box_110000000010010011000110011.half false false

private def pw110 := cornerPower qLo qHi (299/8192:ℚ) (52634401168,52634401172) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (33551297/33554432:ℚ) (9998519205552,9998519205555) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (416831/33554432:ℚ) (9536620568,9536620571) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1227839/33554432:ℚ) (52848108786,52848108790) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (31912897/33554432:ℚ) (9235782865787,9235782865795) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw110,pw100,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (33553539/33554432:ℚ) (9999578189701,9999578189704) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (418685/33554432:ℚ) (9603937990,9603937994) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1225597/33554432:ℚ) (52695242904,52695242909) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (31911043/33554432:ℚ) (9234932454873,9234932454881) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw110,pw85,![pw115,pw116,pw117,pw118]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (149/4096:ℚ) (299/8192:ℚ) pw109.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((149/4096:ℚ):ℝ) ((299/8192:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(149/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (8192/101:ℚ) (61991913968994,61991913971902) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (101/8192:ℚ) (51/4096:ℚ) pw119.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((101/8192:ℚ):ℝ) ((51/4096:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(101/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110001100110 : Fin 3 → ℚ := ![(589/2048:ℚ), (703/2048:ℚ), (-8055699/8388608:ℚ)]

private def mixed_1100000000100100110001100110 : ℚ := (-12:ℚ)

private def form_1100000000100100110001100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110001100110 mixed_1100000000100100110001100110

private theorem check_1100000000100100110001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110001100110) (cross:=mixed_1100000000100100110001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110001100110) (ps:=profiles) box_1100000000100100110001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt17 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1100000000100100110001100111 : RayRectangle := box_110000000010010011000110011.half false true

private theorem check_1100000000100100110001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001100111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110001100111) (main:=2) ![⟨(52773973651,52773973656),
    (1442076971159,1442076971213),
    (1444896290242,1444896290296)⟩,⟨(9497233692,9497233695),
    (764304603376,764304603415),
    (768722179496,768722179535)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9235342061269,9235342061276),
    (9709952718505,9709952718513),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110011 :=
  adaptiveCornerCheck_split box_110000000010010011000110011 false check_1100000000100100110001100110 check_1100000000100100110001100111

private theorem check_11000000001001001100011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011001 :=
  adaptiveCornerCheck_split box_11000000001001001100011001 true check_110000000010010011000110010 check_110000000010010011000110011

private theorem check_1100000000100100110001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001100 :=
  adaptiveCornerCheck_split box_1100000000100100110001100 false check_11000000001001001100011000 check_11000000001001001100011001

private def box_1100000000100100110001101 : RayRectangle := box_110000000010010011000110.half true true

private def box_11000000001001001100011010 : RayRectangle := box_1100000000100100110001101.half false false

private def box_110000000010010011000110100 : RayRectangle := box_11000000001001001100011010.half true false

private def pw120 := cornerPower qLo qHi (103/8192:ℚ) (9720647840,9720647844) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (33550469/33554432:ℚ) (9998128119286,9998128119289) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (425851/33554432:ℚ) (9865769124,9865769128) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1216379/33554432:ℚ) (52068452995,52068453000) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31916165/33554432:ℚ) (9237281934466,9237281934474) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw11,pw120,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (16777005/16777216:ℚ) (9999800666654,9999800666657) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (211155/16777216:ℚ) (9736063301,9736063304) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (610515/16777216:ℚ) (52384357817,52384357822) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15955757/16777216:ℚ) (9235148495037,9235148495044) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw90,pw120,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (4096/51:ℚ) (61738942102367,61738942105257) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (51/4096:ℚ) (103/8192:ℚ) pw129.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((51/4096:ℚ):ℝ) ((103/8192:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(51/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011000110100 : Fin 3 → ℚ := ![(967/4096:ℚ), (51/256:ℚ), (-16080265/16777216:ℚ)]

private def mixed_110000000010010011000110100 : ℚ := (-8:ℚ)

private def form_110000000010010011000110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011000110100 mixed_110000000010010011000110100

private theorem check_110000000010010011000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011000110100) (cross:=mixed_110000000010010011000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011000110100) (ps:=profiles) box_110000000010010011000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt22 pt17 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap10Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_110000000010010011000110101 : RayRectangle := box_11000000001001001100011010.half true true

private def box_1100000000100100110001101010 : RayRectangle := box_110000000010010011000110101.half false false

private def box_11000000001001001100011010100 : RayRectangle := box_1100000000100100110001101010.half true false

private def pw130 := cornerPower qLo qHi (207/16384:ℚ) (9795544551,9795544555) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1048487/1048576:ℚ) (9998654764549,9998654764552) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (13337/1048576:ℚ) (9900050010,9900050014) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (37977/1048576:ℚ) (51992824901,51992824906) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (997351/1048576:ℚ) (9236853947622,9236853947629) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw11,pw130,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (297/8192:ℚ) (52077476812,52077476817) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33552241/33554432:ℚ) (9998965088569,9998965088572) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (424079/33554432:ℚ) (9800782077,9800782080) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1218703/33554432:ℚ) (52226215369,52226215374) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31913841/33554432:ℚ) (9236215880075,9236215880083) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw135,pw120,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (33553357/33554432:ℚ) (9999492222450,9999492222453) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (425011/33554432:ℚ) (9834942863,9834942866) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1217587/33554432:ℚ) (52150434861,52150434866) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (31912909/33554432:ℚ) (9235788370159,9235788370167) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw135,pw130,![pw140,pw141,pw142,pw143]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (297/8192:ℚ) pw42.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((297/8192:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower qLo qHi (1/32768:ℚ) (696916,696919) (by decide +kernel)

private def pw145 := cornerPower (2-qHi) (2-qLo) (8192/103:ℚ) (61489455557017,61489455559889) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (103/8192:ℚ) (207/16384:ℚ) pw145.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((103/8192:ℚ):ℝ) ((207/16384:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(103/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100011010100 : Fin 3 → ℚ := ![(241/1024:ℚ), (205/1024:ℚ), (-16080027/16777216:ℚ)]

private def mixed_11000000001001001100011010100 : ℚ := (-8:ℚ)

private def form_11000000001001001100011010100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100011010100 mixed_11000000001001001100011010100

private theorem check_11000000001001001100011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100011010100) (cross:=mixed_11000000001001001100011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100011010100) (ps:=profiles) box_11000000001001001100011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11000000001001001100011010101 : RayRectangle := box_1100000000100100110001101010.half true true

private theorem check_11000000001001001100011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011010101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100011010101) (main:=2) ![⟨(51938587593,51938587598),
    (1433595442235,1433595442289),
    (1436426565840,1436426565894)⟩,⟨(9833072415,9833072419),
    (775314985286,775314985325),
    (777503760933,777503760972)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236751195171,9236751195179),
    (9710681833643,9710681833651),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101010 :=
  adaptiveCornerCheck_split box_1100000000100100110001101010 true check_11000000001001001100011010100 check_11000000001001001100011010101

private def box_1100000000100100110001101011 : RayRectangle := box_110000000010010011000110101.half false true

private theorem check_1100000000100100110001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110001101011) (main:=2) ![(5195/1048576:ℚ), (477/524288:ℚ), (1:ℚ)] ![(345/65536:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110101 :=
  adaptiveCornerCheck_split box_110000000010010011000110101 false check_1100000000100100110001101010 check_1100000000100100110001101011

private theorem check_11000000001001001100011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011010 :=
  adaptiveCornerCheck_split box_11000000001001001100011010 true check_110000000010010011000110100 check_110000000010010011000110101

private def box_11000000001001001100011011 : RayRectangle := box_1100000000100100110001101.half false true

private theorem check_11000000001001001100011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100011011) (main:=2) ![⟨(52634401168,52634401172),
    (1439253735895,1439253735949),
    (1444896290242,1444896290296)⟩,⟨(9720647840,9720647844),
    (768722179496,768722179535),
    (777503760933,777503760972)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9233463339496,9233463339504),
    (9708494371681,9708494371689),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001101 :=
  adaptiveCornerCheck_split box_1100000000100100110001101 false check_11000000001001001100011010 check_11000000001001001100011011

private theorem check_110000000010010011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000110 :=
  adaptiveCornerCheck_split box_110000000010010011000110 true check_1100000000100100110001100 check_1100000000100100110001101

private def box_110000000010010011000111 : RayRectangle := box_11000000001001001100011.half false true

private theorem check_110000000010010011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011000111) (main:=2) ![⟨(53473879707,53473879712),
    (1444896290242,1444896290296),
    (1456134771730,1456134771784)⟩,⟨(9571491980,9571491983),
    (759868836481,759868836519),
    (777503760933,777503760972)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9229706319171,9229706319179),
    (9705577211643,9705577211652),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100011 :=
  adaptiveCornerCheck_split box_11000000001001001100011 false check_110000000010010011000110 check_110000000010010011000111

private theorem check_1100000000100100110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110001 :=
  adaptiveCornerCheck_split box_1100000000100100110001 true check_11000000001001001100010 check_11000000001001001100011

private theorem check_110000000010010011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011000 :=
  adaptiveCornerCheck_split box_110000000010010011000 false check_1100000000100100110000 check_1100000000100100110001

private def box_110000000010010011001 : RayRectangle := box_11000000001001001100.half true true

private def box_1100000000100100110010 : RayRectangle := box_110000000010010011001.half false false

private def box_11000000001001001100100 : RayRectangle := box_1100000000100100110010.half true false

private def box_110000000010010011001000 : RayRectangle := box_11000000001001001100100.half false false

private def box_1100000000100100110010000 : RayRectangle := box_110000000010010011001000.half true false

private def pw146 := cornerPower qLo qHi (53/4096:ℚ) (10173198944,10173198948) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33542823/33554432:ℚ) (9994516978358,9994516978361) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (445785/33554432:ℚ) (10607685464,10607685468) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1191257/33554432:ℚ) (50374349291,50374349295) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (31928999/33554432:ℚ) (9243169904568,9243169904576) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (73/2048:ℚ) (50694758453,50694758458) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33545575/33554432:ℚ) (9995816669149,9995816669152) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (434841/33554432:ℚ) (10197906332,10197906335) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1204889/33554432:ℚ) (51291058117,51291058122) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (31923559/33554432:ℚ) (9240673977556,9240673977564) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw151,pw6,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (33550005/33554432:ℚ) (9997908962300,9997908962304) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (438603/33554432:ℚ) (10338095530,10338095533) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1200459/33554432:ℚ) (50992485604,50992485609) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31919797/33554432:ℚ) (9238948079424,9238948079432) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw151,pw146,![pw156,pw157,pw158,pw159]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (73/2048:ℚ) pw21.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (1024/13:ℚ) (61243373168978,61243373171832) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (53/4096:ℚ) pw160.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((53/4096:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010000 : Fin 3 → ℚ := ![(1035/4096:ℚ), (563/2048:ℚ), (-16091093/16777216:ℚ)]

private def mixed_1100000000100100110010000 : ℚ := (-10:ℚ)

private def form_1100000000100100110010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010000 mixed_1100000000100100110010000

private theorem check_1100000000100100110010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010000) (cross:=mixed_1100000000100100110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010000) (ps:=profiles) box_1100000000100100110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010001 : RayRectangle := box_110000000010010011001000.half true true

private def box_11000000001001001100100010 : RayRectangle := box_1100000000100100110010001.half false false

private def pw161 := cornerPower qLo qHi (27/2048:ℚ) (10479102518,10479102521) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (16773611/16777216:ℚ) (9996594529919,9996594529922) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (224789/16777216:ℚ) (10751094064,10751094068) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (593429/16777216:ℚ) (50079834316,50079834321) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (15962603/16777216:ℚ) (9241429611553,9241429611561) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw161,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (145/4096:ℚ) (50145524379,50145524384) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33546419/33554432:ℚ) (9996215278678,9996215278681) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (442189/33554432:ℚ) (10472382646,10472382649) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1195853/33554432:ℚ) (50682733780,50682733785) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (31924403/33554432:ℚ) (9241061196986,9241061196994) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw166,pw146,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (8387707/8388608:ℚ) (9998297683773,9998297683776) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (111493/8388608:ℚ) (10614739036,10614739039) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (297861/8388608:ℚ) (50386883141,50386883146) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (7980155/8388608:ℚ) (9239325638146,9239325638154) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw166,pw161,![pw171,pw172,pw173,pw174]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (145/4096:ℚ) pw21.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((145/4096:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (4096/53:ℚ) (60761109334491,60761109337310) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (53/4096:ℚ) (27/2048:ℚ) pw175.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((53/4096:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(53/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100010 : Fin 3 → ℚ := ![(515/2048:ℚ), (1137/4096:ℚ), (-4022739/4194304:ℚ)]

private def mixed_11000000001001001100100010 : ℚ := (-10:ℚ)

private def form_11000000001001001100100010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100010 mixed_11000000001001001100100010

private theorem check_11000000001001001100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100010) (cross:=mixed_11000000001001001100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100010) (ps:=profiles) box_11000000001001001100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100011 : RayRectangle := box_1100000000100100110010001.half false true

private def box_110000000010010011001000110 : RayRectangle := box_11000000001001001100100011.half true false

private def pw176 := cornerPower qLo qHi (107/8192:ℚ) (10325732639,10325732642) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33548625/33554432:ℚ) (9997257169676,9997257169679) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (444079/33554432:ℚ) (10543415722,10543415726) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1193647/33554432:ℚ) (50534627903,50534627908) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31922513/33554432:ℚ) (9240194090695,9240194090703) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw166,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (4194027/4194304:ℚ) (9998953280132,9998953280135) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (55061/4194304:ℚ) (10408604526,10408604530) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (149781/4194304:ℚ) (50843709729,50843709734) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (3989739/4194304:ℚ) (9238083340018,9238083340025) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw151,pw176,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (4096/145:ℚ) (40014377834165,40014377835593) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (145/4096:ℚ) (73/2048:ℚ) pw185.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((145/4096:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(145/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (53/4096:ℚ) (107/8192:ℚ) pw175.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((53/4096:ℚ):ℝ) ((107/8192:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(53/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001000110 : Fin 3 → ℚ := ![(65/256:ℚ), (567/2048:ℚ), (-16092247/16777216:ℚ)]

private def mixed_110000000010010011001000110 : ℚ := (-10:ℚ)

private def form_110000000010010011001000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001000110 mixed_110000000010010011001000110

private theorem check_110000000010010011001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001000110) (cross:=mixed_110000000010010011001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001000110) (ps:=profiles) box_110000000010010011001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110000000010010011001000111 : RayRectangle := box_11000000001001001100100011.half true true

private def box_1100000000100100110010001110 : RayRectangle := box_110000000010010011001000111.half false false

private def pw186 := cornerPower qLo qHi (291/8192:ℚ) (50419865401,50419865406) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33550421/33554432:ℚ) (9998105447791,9998105447794) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (442283/33554432:ℚ) (10475911319,10475911322) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1195947/33554432:ℚ) (50689048281,50689048286) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (31920213/33554432:ℚ) (9239138922489,9239138922497) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw186,pw176,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (33552627/33554432:ℚ) (9999147411493,9999147411496) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (444173/33554432:ℚ) (10546953209,10546953212) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1193741/33554432:ℚ) (50540935589,50540935593) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31918323/33554432:ℚ) (9238271882774,9238271882782) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw186,pw161,![pw191,pw192,pw193,pw194]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (145/4096:ℚ) (291/8192:ℚ) pw185.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((145/4096:ℚ):ℝ) ((291/8192:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(145/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw195 := cornerPower (2-qHi) (2-qLo) (8192/107:ℚ) (60524778359538,60524778362340) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (107/8192:ℚ) (27/2048:ℚ) pw195.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((107/8192:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw195 (B:=(107/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010001110 : Fin 3 → ℚ := ![(573/2048:ℚ), (715/2048:ℚ), (-8053969/8388608:ℚ)]

private def mixed_1100000000100100110010001110 : ℚ := (-12:ℚ)

private def form_1100000000100100110010001110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010001110 mixed_1100000000100100110010001110

private theorem check_1100000000100100110010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010001110) (cross:=mixed_1100000000100100110010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010001110) (ps:=profiles) box_1100000000100100110010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010001111 : RayRectangle := box_110000000010010011001000111.half false true

private def box_11000000001001001100100011110 : RayRectangle := box_1100000000100100110010001111.half true false

private def pw196 := cornerPower qLo qHi (215/16384:ℚ) (10402313257,10402313261) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (33551525/33554432:ℚ) (9998626896965,9998626896968) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (443227/33554432:ℚ) (10511372525,10511372528) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1194843/33554432:ℚ) (50614904799,50614904804) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (31919269/33554432:ℚ) (9238705857629,9238705857637) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw186,pw196,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (4194165/4194304:ℚ) (9999474745625,9999474745628) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (55179/4194304:ℚ) (10443981564,10443981568) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (149643/4194304:ℚ) (50769482796,50769482801) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3989621/4194304:ℚ) (9237650293419,9237650293427) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw151,pw196,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (8192/291:ℚ) (39957250034554,39957250035979) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (291/8192:ℚ) (73/2048:ℚ) pw205.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((291/8192:ℚ):ℝ) ((73/2048:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(291/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (107/8192:ℚ) (215/16384:ℚ) pw195.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((107/8192:ℚ):ℝ) ((215/16384:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw195 (B:=(107/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100011110 : Fin 3 → ℚ := ![(253/2048:ℚ), (-5/64:ℚ), (-4003651/4194304:ℚ)]

private def mixed_11000000001001001100100011110 : ℚ := (0:ℚ)

private def form_11000000001001001100100011110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100011110 mixed_11000000001001001100100011110

private theorem check_11000000001001001100100011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100011110) (cross:=mixed_11000000001001001100100011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100011110) (ps:=profiles) box_11000000001001001100100011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100011111 : RayRectangle := box_1100000000100100110010001111.half true true

private def box_110000000010010011001000111110 : RayRectangle := box_11000000001001001100100011111.half false false

private def pw206 := cornerPower qLo qHi (583/16384:ℚ) (50557242972,50557242977) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (33552423/33554432:ℚ) (9999051054147,9999051054150) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (442329/33554432:ℚ) (10477638276,10477638279) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1195993/33554432:ℚ) (50692138462,50692138467) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (31918119/33554432:ℚ) (9238178299330,9238178299338) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw206,pw196,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (16776763/16777216:ℚ) (9999572049174,9999572049177) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (221637/16777216:ℚ) (10513139228,10513139231) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (597445/16777216:ℚ) (50618060453,50618060458) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15958587/16777216:ℚ) (9237744792355,9237744792363) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw206,pw161,![pw211,pw212,pw213,pw214]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (291/8192:ℚ) (583/16384:ℚ) pw205.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((291/8192:ℚ):ℝ) ((583/16384:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(291/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (16384/215:ℚ) (60407781570488,60407781573282) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (215/16384:ℚ) (27/2048:ℚ) pw215.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((215/16384:ℚ):ℝ) ((27/2048:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw215 (B:=(215/16384:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001000111110 : Fin 3 → ℚ := ![(341/1024:ℚ), (63/128:ℚ), (-16139873/16777216:ℚ)]

private def mixed_110000000010010011001000111110 : ℚ := (-16:ℚ)

private def form_110000000010010011001000111110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001000111110 mixed_110000000010010011001000111110

private theorem check_110000000010010011001000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001000111110) (cross:=mixed_110000000010010011001000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001000111110) (ps:=profiles) box_110000000010010011001000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_110000000010010011001000111111 : RayRectangle := box_11000000001001001100100011111.half false true

private theorem check_110000000010010011001000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000111111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001000111111) (main:=2) ![⟨(50625983480,50625983485),
    (1420805950052,1420805950105),
    (1422231031706,1422231031760)⟩,⟨(10440681832,10440681836),
    (792704653176,792704653215),
    (794859331818,794859331858)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238160408418,9238160408426),
    (9711410909941,9711410909949),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100011111 :=
  adaptiveCornerCheck_split box_11000000001001001100100011111 false check_110000000010010011001000111110 check_110000000010010011001000111111

private theorem check_1100000000100100110010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001111 :=
  adaptiveCornerCheck_split box_1100000000100100110010001111 true check_11000000001001001100100011110 check_11000000001001001100100011111

private theorem check_110000000010010011001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000111 :=
  adaptiveCornerCheck_split box_110000000010010011001000111 false check_1100000000100100110010001110 check_1100000000100100110010001111

private theorem check_11000000001001001100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100011 :=
  adaptiveCornerCheck_split box_11000000001001001100100011 true check_110000000010010011001000110 check_110000000010010011001000111

private theorem check_1100000000100100110010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010001 :=
  adaptiveCornerCheck_split box_1100000000100100110010001 false check_11000000001001001100100010 check_11000000001001001100100011

private theorem check_110000000010010011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001000 :=
  adaptiveCornerCheck_split box_110000000010010011001000 true check_1100000000100100110010000 check_1100000000100100110010001

private def box_110000000010010011001001 : RayRectangle := box_11000000001001001100100.half false true

private def box_1100000000100100110010010 : RayRectangle := box_110000000010010011001001.half true false

private def box_11000000001001001100100100 : RayRectangle := box_1100000000100100110010010.half false false

private def pw216 := cornerPower qLo qHi (147/4096:ℚ) (51246197511,51246197515) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33549141/33554432:ℚ) (9997500881604,9997500881607) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (431275/33554432:ℚ) (10065674277,10065674280) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1209515/33554432:ℚ) (51603526725,51603526730) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (31918933/33554432:ℚ) (9238551717707,9238551717715) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw216,pw6,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (33553581/33554432:ℚ) (9999598028336,9999598028339) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (435027/33554432:ℚ) (10204820927,10204820931) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1205075/33554432:ℚ) (51303608187,51303608192) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (31915181/33554432:ℚ) (9236830553053,9236830553061) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw216,pw146,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower (2-qHi) (2-qLo) (2048/73:ℚ) (39900399355298,39900399356719) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (73/2048:ℚ) (147/4096:ℚ) pw225.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((73/2048:ℚ):ℝ) ((147/4096:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw225 (B:=(73/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100100 : Fin 3 → ℚ := ![(525/2048:ℚ), (563/2048:ℚ), (-16093283/16777216:ℚ)]

private def mixed_11000000001001001100100100 : ℚ := (-10:ℚ)

private def form_11000000001001001100100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100100 mixed_11000000001001001100100100

private theorem check_11000000001001001100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100100) (cross:=mixed_11000000001001001100100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100100) (ps:=profiles) box_11000000001001001100100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap31Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100101 : RayRectangle := box_1100000000100100110010010.half false true

private def box_110000000010010011001001010 : RayRectangle := box_11000000001001001100100101.half true false

private def box_1100000000100100110010010100 : RayRectangle := box_110000000010010011001001010.half false false

private def pw226 := cornerPower qLo qHi (105/8192:ℚ) (10021504699,10021504703) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (16775681/16777216:ℚ) (9998549907008,9998549907011) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (216575/16777216:ℚ) (10135122384,10135122387) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (603647/16777216:ℚ) (51453419256,51453419261) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (15958529/16777216:ℚ) (9237691579318,9237691579326) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw216,pw226,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (295/8192:ℚ) (51522741956,51522741961) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (33550921/33554432:ℚ) (9998341610123,9998341610126) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (429495/33554432:ℚ) (9999908084,9999908087) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1211831/33554432:ℚ) (51760226642,51760226647) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (31916617/33554432:ℚ) (9237489279063,9237489279070) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw231,pw6,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (4194143/4194304:ℚ) (9999391612772,9999391612775) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (53921/4194304:ℚ) (10069114748,10069114752) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (151201/4194304:ℚ) (51609815700,51609815705) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3989343/4194304:ℚ) (9236630094610,9236630094618) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw231,pw226,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower (2-qHi) (2-qLo) (4096/147:ℚ) (39787520238683,39787520240097) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (147/4096:ℚ) (295/8192:ℚ) pw240.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((147/4096:ℚ):ℝ) ((295/8192:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw240 (B:=(147/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (105/8192:ℚ) pw160.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((105/8192:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010010100 : Fin 3 → ℚ := ![(119/512:ℚ), (415/2048:ℚ), (-16078773/16777216:ℚ)]

private def mixed_1100000000100100110010010100 : ℚ := (-8:ℚ)

private def form_1100000000100100110010010100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010010100 mixed_1100000000100100110010010100

private theorem check_1100000000100100110010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010010100) (cross:=mixed_1100000000100100110010010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010010100) (ps:=profiles) box_1100000000100100110010010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010010101 : RayRectangle := box_110000000010010011001001010.half false true

private def box_11000000001001001100100101010 : RayRectangle := box_1100000000100100110010010101.half true false

private def pw241 := cornerPower qLo qHi (209/16384:ℚ) (9945973403,9945973406) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (33552033/33554432:ℚ) (9998866842528,9998866842531) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (430431/33554432:ℚ) (10034470921,10034470924) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1210719/33554432:ℚ) (51684967147,51684967152) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (31915681/33554432:ℚ) (9237059912510,9237059912518) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw231,pw241,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (33553811/33554432:ℚ) (9999706668737,9999706668740) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (428653/33554432:ℚ) (9968853921,9968853925) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1213037/33554432:ℚ) (51841893677,51841893681) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (31913363/33554432:ℚ) (9235996619785,9235996619793) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw11,pw241,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower (2-qHi) (2-qLo) (8192/295:ℚ) (39731487307807,39731487309218) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (295/8192:ℚ) (37/1024:ℚ) pw250.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((295/8192:ℚ):ℝ) ((37/1024:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw250 (B:=(295/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (209/16384:ℚ) pw160.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((209/16384:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100100101010 : Fin 3 → ℚ := ![(479/2048:ℚ), (207/1024:ℚ), (-8039777/8388608:ℚ)]

private def mixed_11000000001001001100100101010 : ℚ := (-8:ℚ)

private def form_11000000001001001100100101010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100100101010 mixed_11000000001001001100100101010

private theorem check_11000000001001001100100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100100101010) (cross:=mixed_11000000001001001100100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100100101010) (ps:=profiles) box_11000000001001001100100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt3 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_11000000001001001100100101011 : RayRectangle := box_1100000000100100110010010101.half true true

private theorem check_11000000001001001100100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100100101011) (main:=2) ![⟨(51661220069,51661220074),
    (1430760346166,1430760346220),
    (1433595442235,1433595442289)⟩,⟨(9983712689,9983712693),
    (779688173491,779688173530),
    (781868252471,781868252511)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236751195171,9236751195179),
    (9710681833643,9710681833651),
    (9711775433527,9711775433535)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010101 :=
  adaptiveCornerCheck_split box_1100000000100100110010010101 true check_11000000001001001100100101010 check_11000000001001001100100101011

private theorem check_110000000010010011001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001010 :=
  adaptiveCornerCheck_split box_110000000010010011001001010 false check_1100000000100100110010010100 check_1100000000100100110010010101

private def box_110000000010010011001001011 : RayRectangle := box_11000000001001001100100101.half true true

private theorem check_110000000010010011001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001001011) (main:=2) ![⟨(51522741956,51522741961),
    (1427921258565,1427921258618),
    (1433595442235,1433595442289)⟩,⟨(10097246685,10097246688),
    (781868252471,781868252511),
    (786215526055,786215526095)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9709952718505,9709952718513),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100101 :=
  adaptiveCornerCheck_split box_11000000001001001100100101 true check_110000000010010011001001010 check_110000000010010011001001011

private theorem check_1100000000100100110010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010010 :=
  adaptiveCornerCheck_split box_1100000000100100110010010 false check_11000000001001001100100100 check_11000000001001001100100101

private def box_1100000000100100110010011 : RayRectangle := box_110000000010010011001001.half true true

private def box_11000000001001001100100110 : RayRectangle := box_1100000000100100110010011.half false false

private def box_110000000010010011001001100 : RayRectangle := box_11000000001001001100100110.half true false

private def box_1100000000100100110010011000 : RayRectangle := box_110000000010010011001001100.half false false

private def pw251 := cornerPower qLo qHi (293/8192:ℚ) (50970202750,50970202755) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (16775897/16777216:ℚ) (9998753954489,9998753954492) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (218407/16777216:ℚ) (10271341181,10271341184) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (601383/16777216:ℚ) (51147892187,51147892191) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (15958745/16777216:ℚ) (9237889752582,9237889752590) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw251,pw146,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (4194251/4194304:ℚ) (9999799721950,9999799721953) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (54837/4194304:ℚ) (10341570074,10341570077) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (150069/4194304:ℚ) (50998746992,50998746997) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (3989451/4194304:ℚ) (9237026425898,9237026425906) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw251,pw176,![pw256,pw257,pw258,pw259]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (73/2048:ℚ) (293/8192:ℚ) pw225.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((73/2048:ℚ):ℝ) ((293/8192:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw225 (B:=(73/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010011000 : Fin 3 → ℚ := ![(577/2048:ℚ), (713/2048:ℚ), (-16108891/16777216:ℚ)]

private def mixed_1100000000100100110010011000 : ℚ := (-12:ℚ)

private def form_1100000000100100110010011000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010011000 mixed_1100000000100100110010011000

private theorem check_1100000000100100110010011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010011000) (cross:=mixed_1100000000100100110010011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010011000) (ps:=profiles) box_1100000000100100110010011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt34 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap36Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010011001 : RayRectangle := box_110000000010010011001001100.half false true

private theorem check_1100000000100100110010011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010011001) (main:=2) ![⟨(51108131371,51108131376),
    (1425078160206,1425078160259),
    (1427921258565,1427921258618)⟩,⟨(10249361065,10249361069),
    (786215526055,786215526095),
    (790545811091,790545811131)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9710681833643,9710681833651),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001100 :=
  adaptiveCornerCheck_split box_110000000010010011001001100 false check_1100000000100100110010011000 check_1100000000100100110010011001

private def box_110000000010010011001001101 : RayRectangle := box_11000000001001001100100110.half true true

private theorem check_110000000010010011001001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001001101) (main:=2) ![⟨(50970202750,50970202755),
    (1422231031706,1422231031760),
    (1427921258565,1427921258618)⟩,⟨(10402313257,10402313261),
    (790545811091,790545811131),
    (794859331818,794859331858)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9709952718505,9709952718513),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100110 :=
  adaptiveCornerCheck_split box_11000000001001001100100110 true check_110000000010010011001001100 check_110000000010010011001001101

private def box_11000000001001001100100111 : RayRectangle := box_1100000000100100110010011.half false true

private theorem check_11000000001001001100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001100100111) (main:=2) ![(5111/1048576:ℚ), (999/1048576:ℚ), (1:ℚ)] ![(2731/524288:ℚ), (1107/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010011 :=
  adaptiveCornerCheck_split box_1100000000100100110010011 false check_11000000001001001100100110 check_11000000001001001100100111

private theorem check_110000000010010011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001001 :=
  adaptiveCornerCheck_split box_110000000010010011001001 true check_1100000000100100110010010 check_1100000000100100110010011

private theorem check_11000000001001001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100100 :=
  adaptiveCornerCheck_split box_11000000001001001100100 false check_110000000010010011001000 check_110000000010010011001001

private def box_11000000001001001100101 : RayRectangle := box_1100000000100100110010.half true true

private def box_110000000010010011001010 : RayRectangle := box_11000000001001001100101.half false false

private def box_1100000000100100110010100 : RayRectangle := box_110000000010010011001010.half true false

private def box_11000000001001001100101000 : RayRectangle := box_1100000000100100110010100.half false false

private def box_110000000010010011001010000 : RayRectangle := box_11000000001001001100101000.half true false

private def pw260 := cornerPower qLo qHi (109/8192:ℚ) (10633305359,10633305363) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (33549419/33554432:ℚ) (9997632184676,9997632184679) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (451477/33554432:ℚ) (10823159574,10823159577) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1184661/33554432:ℚ) (49932982977,49932982981) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (31923307/33554432:ℚ) (9240558363437,9240558363445) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw260,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (33553029/33554432:ℚ) (9999337293148,9999337293151) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (447867/33554432:ℚ) (10686315299,10686315303) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (1189243/33554432:ℚ) (50239432008,50239432013) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (31918725/33554432:ℚ) (9238456298231,9238456298239) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw166,pw260,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower (2-qHi) (2-qLo) (2048/27:ℚ) (60291552280249,60291552283035) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (109/8192:ℚ) pw269.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((109/8192:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw269 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001010000 : Fin 3 → ℚ := ![(461/2048:ℚ), (427/2048:ℚ), (-8037837/8388608:ℚ)]

private def mixed_110000000010010011001010000 : ℚ := (-8:ℚ)

private def form_110000000010010011001010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001010000 mixed_110000000010010011001010000

private theorem check_110000000010010011001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001010000) (cross:=mixed_110000000010010011001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001010000) (ps:=profiles) box_110000000010010011001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt50 pt32 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap21Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_110000000010010011001010001 : RayRectangle := box_11000000001001001100101000.half true true

private def box_1100000000100100110010100010 : RayRectangle := box_110000000010010011001010001.half false false

private def pw270 := cornerPower qLo qHi (55/4096:ℚ) (10788337983,10788337986) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (8387903/8388608:ℚ) (9998667989853,9998667989856) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (113345/8388608:ℚ) (10895554975,10895554979) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (295617/8388608:ℚ) (49786557792,49786557797) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (7980351/8388608:ℚ) (9239685310560,9239685310568) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw270,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (289/8192:ℚ) (49871736177,49871736181) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33551225/33554432:ℚ) (9998485197826,9998485197829) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (449671/33554432:ℚ) (10754619200,10754619203) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1186951/33554432:ℚ) (50086054111,50086054115) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (31921017/33554432:ℚ) (9239507767537,9239507767545) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw275,pw260,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (33553421/33554432:ℚ) (9999522452661,9999522452664) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (451571/33554432:ℚ) (10826731412,10826731415) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1184755/33554432:ℚ) (49939262842,49939262847) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (31919117/33554432:ℚ) (9238636127547,9238636127554) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw275,pw270,![pw280,pw281,pw282,pw283]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (289/8192:ℚ) pw21.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((289/8192:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (8192/109:ℚ) (60061362117531,60061362120300) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (109/8192:ℚ) (55/4096:ℚ) pw284.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((109/8192:ℚ):ℝ) ((55/4096:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(109/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110010100010 : Fin 3 → ℚ := ![(569/2048:ℚ), (719/2048:ℚ), (-8053607/8388608:ℚ)]

private def mixed_1100000000100100110010100010 : ℚ := (-12:ℚ)

private def form_1100000000100100110010100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110010100010 mixed_1100000000100100110010100010

private theorem check_1100000000100100110010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110010100010) (cross:=mixed_1100000000100100110010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110010100010) (ps:=profiles) box_1100000000100100110010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_1100000000100100110010100011 : RayRectangle := box_110000000010010011001010001.half false true

private def box_11000000001001001100101000110 : RayRectangle := box_1100000000100100110010100011.half true false

private def pw285 := cornerPower qLo qHi (219/16384:ℚ) (10710718145,10710718149) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (33552323/33554432:ℚ) (9999003820280,9999003820283) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (450621/33554432:ℚ) (10790653073,10790653077) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (1185853/33554432:ℚ) (50012638600,50012638605) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (31920067/33554432:ℚ) (9239071943748,9239071943756) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw275,pw285,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (33554129/33554432:ℚ) (9999856876619,9999856876622) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (448815/33554432:ℚ) (10722188899,10722188902) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1188143/33554432:ℚ) (50165799724,50165799729) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (31917777/33554432:ℚ) (9238021410225,9238021410233) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw166,pw285,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower (2-qHi) (2-qLo) (8192/289:ℚ) (40071785067557,40071785068989) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (289/8192:ℚ) (145/4096:ℚ) pw294.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((289/8192:ℚ):ℝ) ((145/4096:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw294 (B:=(289/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (109/8192:ℚ) (219/16384:ℚ) pw284.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((109/8192:ℚ):ℝ) ((219/16384:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(109/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100101000110 : Fin 3 → ℚ := ![(85/256:ℚ), (63/128:ℚ), (-16139293/16777216:ℚ)]

private def mixed_11000000001001001100101000110 : ℚ := (-16:ℚ)

private def form_11000000001001001100101000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100101000110 mixed_11000000001001001100101000110

private theorem check_11000000001001001100101000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100101000110) (cross:=mixed_11000000001001001100101000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100101000110) (ps:=profiles) box_11000000001001001100101000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt51 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_11000000001001001100101000111 : RayRectangle := box_1100000000100100110010100011.half true true

private theorem check_11000000001001001100101000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101000111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100101000111) (main:=2) ![⟨(50008561126,50008561131),
    (1413665269105,1413665269159),
    (1416524605944,1416524605998)⟩,⟨(10749502207,10749502211),
    (801298658074,801298658114),
    (803436952434,803436952474)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238630163799,9238630163806),
    (9711410909941,9711410909949),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100011 :=
  adaptiveCornerCheck_split box_1100000000100100110010100011 true check_11000000001001001100101000110 check_11000000001001001100101000111

private theorem check_110000000010010011001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010001 :=
  adaptiveCornerCheck_split box_110000000010010011001010001 false check_1100000000100100110010100010 check_1100000000100100110010100011

private theorem check_11000000001001001100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101000 :=
  adaptiveCornerCheck_split box_11000000001001001100101000 true check_110000000010010011001010000 check_110000000010010011001010001

private def box_11000000001001001100101001 : RayRectangle := box_1100000000100100110010100.half false true

private def box_110000000010010011001010010 : RayRectangle := box_11000000001001001100101001.half true false

private def box_1100000000100100110010100100 : RayRectangle := box_110000000010010011001010010.half false false

private def box_11000000001001001100101001000 : RayRectangle := box_1100000000100100110010100100.half true false

private def pw295 := cornerPower qLo qHi (217/16384:ℚ) (10556100018,10556100021) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (33551929/33554432:ℚ) (9998817719642,9998817719645) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (446919/33554432:ℚ) (10650486090,10650486094) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1190343/33554432:ℚ) (50313104142,50313104147) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (31919673/33554432:ℚ) (9238891193792,9238891193800) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw166,pw295,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (16776865/16777216:ℚ) (9999668408372,9999668408375) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (222559/16777216:ℚ) (10582540567,10582540570) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (596319/16777216:ℚ) (50466939243,50466939248) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (15958689/16777216:ℚ) (9237838374178,9237838374186) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw186,pw295,![pw300,pw301,pw302,pw303]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (27/2048:ℚ) (217/16384:ℚ) pw269.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((27/2048:ℚ):ℝ) ((217/16384:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw269 (B:=(27/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001001100101001000 : Fin 3 → ℚ := ![(681/2048:ℚ), (503/1024:ℚ), (-8069683/8388608:ℚ)]

private def mixed_11000000001001001100101001000 : ℚ := (-16:ℚ)

private def form_11000000001001001100101001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001001100101001000 mixed_11000000001001001100101001000

private theorem check_11000000001001001100101001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001001100101001000) (cross:=mixed_11000000001001001100101001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001001100101001000) (ps:=profiles) box_11000000001001001100101001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt57 pt36 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap25Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_11000000001001001100101001001 : RayRectangle := box_1100000000100100110010100100.half true true

private theorem check_11000000001001001100101001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100101001001) (main:=2) ![⟨(50282625837,50282625842),
    (1416524605944,1416524605998),
    (1419379853521,1419379853574)⟩,⟨(10594676733,10594676737),
    (797009874268,797009874308),
    (799156307471,799156307510)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238630163799,9238630163806),
    (9711410909941,9711410909949),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100100 :=
  adaptiveCornerCheck_split box_1100000000100100110010100100 true check_11000000001001001100101001000 check_11000000001001001100101001001

private def box_1100000000100100110010100101 : RayRectangle := box_110000000010010011001010010.half false true

private theorem check_1100000000100100110010100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010100101) (main:=2) ![⟨(50557242972,50557242977),
    (1419379853521,1419379853574),
    (1422231031706,1422231031760)⟩,⟨(10556100018,10556100021),
    (794859331818,794859331858),
    (799156307471,799156307510)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9710681833643,9710681833651),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010010 :=
  adaptiveCornerCheck_split box_110000000010010011001010010 false check_1100000000100100110010100100 check_1100000000100100110010100101

private def box_110000000010010011001010011 : RayRectangle := box_11000000001001001100101001.half true true

private theorem check_110000000010010011001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010011) (main:=2) ![⟨(50419865401,50419865406),
    (1416524605944,1416524605998),
    (1422231031706,1422231031760)⟩,⟨(10710718145,10710718149),
    (799156307471,799156307510),
    (803436952434,803436952474)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9709952718505,9709952718513),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101001 :=
  adaptiveCornerCheck_split box_11000000001001001100101001 true check_110000000010010011001010010 check_110000000010010011001010011

private theorem check_1100000000100100110010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010100 :=
  adaptiveCornerCheck_split box_1100000000100100110010100 false check_11000000001001001100101000 check_11000000001001001100101001

private def box_1100000000100100110010101 : RayRectangle := box_110000000010010011001010.half true true

private def box_11000000001001001100101010 : RayRectangle := box_1100000000100100110010101.half false false

private def box_110000000010010011001010100 : RayRectangle := box_11000000001001001100101010.half true false

private def box_1100000000100100110010101000 : RayRectangle := box_110000000010010011001010100.half false false

private def box_11000000001001001100101010000 : RayRectangle := box_1100000000100100110010101000.half true false

private def box_110000000010010011001010100000 : RayRectangle := box_11000000001001001100101010000.half false false

private def pw304 := cornerPower qLo qHi (221/16384:ℚ) (10866164480,10866164484) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (8388177/8388608:ℚ) (9999185671123,9999185671126) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (113583/8388608:ℚ) (10931838502,10931838506) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (295343/8388608:ℚ) (49713438078,49713438083) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (7980113/8388608:ℚ) (9239248566159,9239248566166) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw304,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (577/16384:ℚ) (49735049631,49735049635) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (33552517/33554432:ℚ) (9999095454058,9999095454061) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (452475/33554432:ℚ) (10861104051,10861104055) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1183611/33554432:ℚ) (49862855357,49862855362) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (31920261/33554432:ℚ) (9239160942937,9239160942945) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw309,pw270,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (33553613/33554432:ℚ) (9999613143496,9999613143499) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (453427/33554432:ℚ) (10897345239,10897345242) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (1182515/33554432:ℚ) (49789694287,49789694292) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (31919309/33554432:ℚ) (9238724207683,9238724207691) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw309,pw304,![pw314,pw315,pw316,pw317]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (577/16384:ℚ) pw21.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((577/16384:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw318 := cornerPower (2-qHi) (2-qLo) (4096/55:ℚ) (59834141039545,59834141042298) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (55/4096:ℚ) (221/16384:ℚ) pw318.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((55/4096:ℚ):ℝ) ((221/16384:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw318 (B:=(55/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010011001010100000 : Fin 3 → ℚ := ![(119/1024:ℚ), (-9/128:ℚ), (-4002999/4194304:ℚ)]

private def mixed_110000000010010011001010100000 : ℚ := (0:ℚ)

private def form_110000000010010011001010100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010011001010100000 mixed_110000000010010011001010100000

private theorem check_110000000010010011001010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010011001010100000) (cross:=mixed_110000000010010011001010100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010011001010100000) (ps:=profiles) box_110000000010010011001010100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_110000000010010011001010100001 : RayRectangle := box_11000000001001001100101010000.half false true

private theorem check_110000000010010011001010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010100001) (main:=2) ![⟨(49803375597,49803375602),
    (1412234060958,1412234061011),
    (1413665269105,1413665269159)⟩,⟨(10827225423,10827225427),
    (803436952434,803436952474),
    (805571216614,805571216654)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9239099927995,9239099928003),
    (9711775433527,9711775433535),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101010000 :=
  adaptiveCornerCheck_split box_11000000001001001100101010000 false check_110000000010010011001010100000 check_110000000010010011001010100001

private def box_11000000001001001100101010001 : RayRectangle := box_1100000000100100110010101000.half true true

private theorem check_11000000001001001100101010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101010001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001100101010001) (main:=2) ![⟨(49735049631,49735049635),
    (1410801822968,1410801823021),
    (1413665269105,1413665269159)⟩,⟨(10905155105,10905155109),
    (805571216614,805571216654),
    (807701476396,807701476436)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9238630163799,9238630163806),
    (9711410909941,9711410909949),
    (9712504451578,9712504451586)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100110010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101000 :=
  adaptiveCornerCheck_split box_1100000000100100110010101000 true check_11000000001001001100101010000 check_11000000001001001100101010001

private def box_1100000000100100110010101001 : RayRectangle := box_110000000010010011001010100.half false true

private theorem check_1100000000100100110010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110010101001) (main:=2) ![⟨(50008561126,50008561131),
    (1413665269105,1413665269159),
    (1416524605944,1416524605998)⟩,⟨(10866164480,10866164484),
    (803436952434,803436952474),
    (807701476396,807701476436)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9710681833643,9710681833651),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010100 :=
  adaptiveCornerCheck_split box_110000000010010011001010100 false check_1100000000100100110010101000 check_1100000000100100110010101001

private def box_110000000010010011001010101 : RayRectangle := box_11000000001001001100101010.half true true

private theorem check_110000000010010011001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010011001010101) (main:=2) ![⟨(49871736177,49871736181),
    (1410801822968,1410801823021),
    (1416524605944,1416524605998)⟩,⟨(11022435904,11022435907),
    (807701476396,807701476436),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9236281475054,9236281475062),
    (9709952718505,9709952718513),
    (9712139947406,9712139947414)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001001100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101010 :=
  adaptiveCornerCheck_split box_11000000001001001100101010 true check_110000000010010011001010100 check_110000000010010011001010101

private def box_11000000001001001100101011 : RayRectangle := box_1100000000100100110010101.half false true

private theorem check_11000000001001001100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001100101011) (main:=2) ![(625/131072:ℚ), (265/262144:ℚ), (1:ℚ)] ![(5345/1048576:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010101 :=
  adaptiveCornerCheck_split box_1100000000100100110010101 false check_11000000001001001100101010 check_11000000001001001100101011

private theorem check_110000000010010011001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001010 :=
  adaptiveCornerCheck_split box_110000000010010011001010 true check_1100000000100100110010100 check_1100000000100100110010101

private def box_110000000010010011001011 : RayRectangle := box_11000000001001001100101.half false true

private theorem check_110000000010010011001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011001011) (main:=2) ![(5055/1048576:ℚ), (1029/1048576:ℚ), (1:ℚ)] ![(2731/524288:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100101 :=
  adaptiveCornerCheck_split box_11000000001001001100101 false check_110000000010010011001010 check_110000000010010011001011

private theorem check_1100000000100100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110010 :=
  adaptiveCornerCheck_split box_1100000000100100110010 true check_11000000001001001100100 check_11000000001001001100101

private def box_1100000000100100110011 : RayRectangle := box_110000000010010011001.half false true

private theorem check_1100000000100100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100110011) (main:=2) ![⟨(52913682503,52913682507),
    (1433595442235,1433595442289),
    (1456134771730,1456134771784)⟩,⟨(10479102518,10479102521),
    (777503760933,777503760972),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9222193971610,9222193971618),
    (9699741024425,9699741024433),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011001 :=
  adaptiveCornerCheck_split box_110000000010010011001 false check_1100000000100100110010 check_1100000000100100110011

private theorem check_11000000001001001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001100 :=
  adaptiveCornerCheck_split box_11000000001001001100 true check_110000000010010011000 check_110000000010010011001

private def box_11000000001001001101 : RayRectangle := box_1100000000100100110.half false true

private def box_110000000010010011010 : RayRectangle := box_11000000001001001101.half true false

private def box_1100000000100100110100 : RayRectangle := box_110000000010010011010.half false false

private def box_11000000001001001101000 : RayRectangle := box_1100000000100100110100.half true false

private def box_110000000010010011010000 : RayRectangle := box_11000000001001001101000.half false false

private def box_1100000000100100110100000 : RayRectangle := box_110000000010010011010000.half true false

private def box_11000000001001001101000000 : RayRectangle := box_1100000000100100110100000.half false false

private def box_110000000010010011010000000 : RayRectangle := box_11000000001001001101000000.half true false

private def box_1100000000100100110100000000 : RayRectangle := box_110000000010010011010000000.half false false

private def pw319 := cornerPower qLo qHi (97/8192:ℚ) (8838577715,8838577718) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (16775513/16777216:ℚ) (9998391204474,9998391204477) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (200359/16777216:ℚ) (8958970541,8958970544) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (624295/16777216:ℚ) (54270707912,54270707917) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (15954265/16777216:ℚ) (9233779813508,9233779813516) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw48,pw319,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (305/8192:ℚ) (54318250618,54318250623) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (33550493/33554432:ℚ) (9998139455040,9998139455043) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (397155/33554432:ℚ) (8833042695,8833042699) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (1253219/33554432:ℚ) (54589951536,54589951541) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (31907997/33554432:ℚ) (9233535348449,9233535348457) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw324,pw1,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (33552763/33554432:ℚ) (9999211649914,9999211649917) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (398981/33554432:ℚ) (8897497205,8897497209) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1250949/33554432:ℚ) (54433312362,54433312366) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (31906171/33554432:ℚ) (9232697855867,9232697855875) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw324,pw319,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower (2-qHi) (2-qLo) (512/19:ℚ) (39239000164545,39239000165926) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (305/8192:ℚ) pw333.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((305/8192:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw333 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (97/8192:ℚ) pw22.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((97/8192:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110100000000 : Fin 3 → ℚ := ![(301/1024:ℚ), (693/2048:ℚ), (-16114327/16777216:ℚ)]

private def mixed_1100000000100100110100000000 : ℚ := (-12:ℚ)

private def form_1100000000100100110100000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110100000000 mixed_1100000000100100110100000000

private theorem check_1100000000100100110100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110100000000) (cross:=mixed_1100000000100100110100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110100000000) (ps:=profiles) box_1100000000100100110100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1100000000100100110100000001 : RayRectangle := box_110000000010010011010000000.half false true

private theorem check_1100000000100100110100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110100000001) (main:=2) ![(1355/262144:ℚ), (213/262144:ℚ), (1:ℚ)] ![(5757/1048576:ℚ), (467/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010000000 :=
  adaptiveCornerCheck_split box_110000000010010011010000000 false check_1100000000100100110100000000 check_1100000000100100110100000001

private def box_110000000010010011010000001 : RayRectangle := box_11000000001001001101000000.half true true

private theorem check_110000000010010011010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011010000001) (main:=2) ![(337/65536:ℚ), (433/524288:ℚ), (1:ℚ)] ![(5757/1048576:ℚ), (949/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001101000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000000 :=
  adaptiveCornerCheck_split box_11000000001001001101000000 true check_110000000010010011010000000 check_110000000010010011010000001

private def box_11000000001001001101000001 : RayRectangle := box_1100000000100100110100000.half false true

private theorem check_11000000001001001101000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001101000001) (main:=2) ![(5449/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(727/131072:ℚ), (949/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100000 :=
  adaptiveCornerCheck_split box_1100000000100100110100000 false check_11000000001001001101000000 check_11000000001001001101000001

private def box_1100000000100100110100001 : RayRectangle := box_110000000010010011010000.half true true

private theorem check_1100000000100100110100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110100001) (main:=2) ![(337/65536:ℚ), (881/1048576:ℚ), (1:ℚ)] ![(727/131072:ℚ), (245/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010000 :=
  adaptiveCornerCheck_split box_110000000010010011010000 true check_1100000000100100110100000 check_1100000000100100110100001

private def box_110000000010010011010001 : RayRectangle := box_11000000001001001101000.half false true

private theorem check_110000000010010011010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011010001) (main:=2) ![(2753/524288:ℚ), (213/262144:ℚ), (1:ℚ)] ![(371/65536:ℚ), (245/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101000 :=
  adaptiveCornerCheck_split box_11000000001001001101000 false check_110000000010010011010000 check_110000000010010011010001

private def box_11000000001001001101001 : RayRectangle := box_1100000000100100110100.half true true

private theorem check_11000000001001001101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001001101001) (main:=2) ![(337/65536:ℚ), (455/524288:ℚ), (1:ℚ)] ![(371/65536:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110100 :=
  adaptiveCornerCheck_split box_1100000000100100110100 true check_11000000001001001101000 check_11000000001001001101001

private def box_1100000000100100110101 : RayRectangle := box_110000000010010011010.half false true

private theorem check_1100000000100100110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100110101) (main:=2) ![(5621/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1043/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011010 :=
  adaptiveCornerCheck_split box_110000000010010011010 false check_1100000000100100110100 check_1100000000100100110101

private def box_110000000010010011011 : RayRectangle := box_11000000001001001101.half true true

private theorem check_110000000010010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010011011) (main:=2) ![(337/65536:ℚ), (969/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001101 :=
  adaptiveCornerCheck_split box_11000000001001001101 true check_110000000010010011010 check_110000000010010011011

private theorem check_1100000000100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110 :=
  adaptiveCornerCheck_split box_1100000000100100110 false check_11000000001001001100 check_11000000001001001101

private def box_1100000000100100111 : RayRectangle := box_110000000010010011.half true true

private theorem check_1100000000100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100111) (main:=2) ![⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9192167164712,9192167164720),
    (9676371313717,9676371313726),
    (9711410909941,9711410909949)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011 :=
  adaptiveCornerCheck_split box_110000000010010011 true check_1100000000100100110 check_1100000000100100111

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((9/256:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) (hy : ((3/256:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110000000010010011.horizontal.Contains x := hx
  have hY : box_110000000010010011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110000000010010011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin4P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin4P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def box_0 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (178691/524288:ℚ) (1815858305998,1815858306022) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (345597/524288:ℚ) (5165612932472,5165612932498) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (702979/524288:ℚ) (15917707922526,15917707922578) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5251983/8388608:ℚ) (4760708422009,4760708422036) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3136625/8388608:ℚ) (2103103998945,2103103998970) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1057679/8388608:ℚ) (375479417000,375479417011) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (9446287/8388608:ℚ) (12070867290673,12070867290691) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-295775/2097152:ℚ), (1812925/16777216:ℚ), (-1725303/2097152:ℚ)]

private def mixed_000 : ℚ := (-1751031/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (16242557/33554432:ℚ) (3166543517642,3166543517670) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (534659/33554432:ℚ) (14149975595,14149975599) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (49796989/33554432:ℚ) (18695921683147,18695921683228) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (23266905/33554432:ℚ) (5597229210436,5597229210461) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6489689/33554432:ℚ) (739755216249,739755216265) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10287527/33554432:ℚ) (1535389588956,1535389588978) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (40044121/33554432:ℚ) (13234498370442,13234498370470) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2487527/8388608:ℚ), (531995/4194304:ℚ), (-13814307/16777216:ℚ)]

private def mixed_0010 : ℚ := (1123267/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (2424255/4194304:ℚ) (4194204333238,4194204333265) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (327103/4194304:ℚ) (175347902460,175347902468) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (721473/4194304:ℚ) (614315606530,614315606544) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5569983/4194304:ℚ) (15676814336806,15676814336857) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (6590767/8388608:ℚ) (6822898813006,6822898813027) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1797841/8388608:ℚ) (870477143484,870477143501) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (299311/8388608:ℚ) (50776204601,50776204606) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8687919/8388608:ℚ) (10571397951696,10571397951703) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-9069/32768:ℚ), (-784073/8388608:ℚ), (-3735247/4194304:ℚ)]

private def mixed_00110 : ℚ := (-2203653/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (24425439/33554432:ℚ) (6045354353514,6045354353538) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (740385/33554432:ℚ) (23704939200,23704939204) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (41202655/33554432:ℚ) (13846484462802,13846484462836) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (27389031/33554432:ℚ) (7248510065847,7248510065866) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2223207/33554432:ℚ) (135423417162,135423417169) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (6165401/33554432:ℚ) (682028807996,682028808011) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (35777639/33554432:ℚ) (11070312641081,11070312641092) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2139985/4194304:ℚ), (36089/2097152:ℚ), (-14733941/16777216:ℚ)]

private def mixed_001110 : ℚ := (909273/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw59 := cornerPower qLo qHi (25718527/33554432:ℚ) (6560407368450,6560407368471) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (552703/33554432:ℚ) (14914298479,14914298482) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3641601/33554432:ℚ) (296054030723,296054030733) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (38301439/33554432:ℚ) (12333325285784,12333325285805) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (14729061/16777216:ℚ) (8135393360694,8135393360709) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2048155/16777216:ℚ) (356749427557,356749427568) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (48997/16777216:ℚ) (961241803,961241806) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16826213/16777216:ℚ) (10046327540194,10046327540198) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-498951/1048576:ℚ), (-1347257/4194304:ℚ), (-1971995/2097152:ℚ)]

private def mixed_0011110 : ℚ := (-900983/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw56,pw68,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (28520533/33554432:ℚ) (7728833016914,7728833016930) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (839595/33554432:ℚ) (28933247742,28933247747) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (36909141/33554432:ℚ) (11630333314577,11630333314592) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (29797557/33554432:ℚ) (8284469444449,8284469444463) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (437429/33554432:ℚ) (10294271151,10294271154) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3756875/33554432:ℚ) (311044461088,311044461098) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33991861/33554432:ℚ) (10207408468102,10207408468106) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(151701/262144:ℚ), (-155687/1048576:ℚ), (-15428867/16777216:ℚ)]

private def mixed_00111110 : ℚ := (49185/32768:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw46,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def pw80 := cornerPower qLo qHi (8154437/8388608:ℚ) (9561178589334,9561178589340) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (234171/8388608:ℚ) (34412780790,34412780794) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw80,pw81,pw81,pw80]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-531237/1048576:ℚ), (-723039/2097152:ℚ), (-3960133/4194304:ℚ)]

private def mixed_00111111 : ℚ := (-941301/131072:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 2 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw68,pw83] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw84 := cornerPower qLo qHi (4348813/8388608:ℚ) (3530041569308,3530041569336) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8234099/8388608:ℚ) (9709643943136,9709643943141) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (8543117/8388608:ℚ) (10293501501110,10293501501115) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw84,pw85,pw84,pw86]⟩

private def pw87 := cornerPower qLo qHi (13562873/16777216:ℚ) (7138383324613,7138383324632) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (11602951/16777216:ℚ) (5573987324126,5573987324151) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (5174265/16777216:ℚ) (1549844976565,1549844976588) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw87,pw88,pw89,pw87]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0100 : Fin 3 → ℚ := ![(-295775/2097152:ℚ), (264001/1048576:ℚ), (-1725303/2097152:ℚ)]

private def mixed_0100 : ℚ := (-79393/2097152:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw82,pw32,pw58] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw90 := cornerPower qLo qHi (2981661/4194304:ℚ) (5822452555674,5822452555698) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5406947/4194304:ℚ) (14955778129069,14955778129112) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw90,pw91,pw90,pw90]⟩

private def pw92 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1374783/2097152:ℚ) (5120644244048,5120644244074) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1770945/2097152:ℚ) (7649347473737,7649347473753) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (850495/2097152:ℚ) (2391999252676,2391999252702) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1899071/2097152:ℚ) (8544880924958,8544880924970) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw92,pw7,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (28372605/33554432:ℚ) (7665392625062,7665392625079) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (38736259/33554432:ℚ) (12555979540939,12555979540961) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (19983997/33554432:ℚ) (4398214395578,4398214395605) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw92,pw0,![pw97,pw98,pw99,pw99]⟩

private def pw100 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw100.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-488931/4194304:ℚ), (282301/1048576:ℚ), (-3223235/4194304:ℚ)]

private def mixed_01010 : ℚ := (81959/2097152:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw102,pw31,pw103] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw104 := cornerPower qLo qHi (25399133/33554432:ℚ) (6431746232785,6431746232808) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (33321123/33554432:ℚ) (9890019515262,9890019515265) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (17010525/33554432:ℚ) (3407101468070,3407101468098) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw104,pw105,pw106,pw104]⟩

private def pw107 := cornerPower qLo qHi (15030389/16777216:ℚ) (8400759568236,8400759568249) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (14329739/16777216:ℚ) (7788596537050,7788596537066) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (6641781/16777216:ℚ) (2302263721558,2302263721584) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (10836085/16777216:ℚ) (5001483529069,5001483529095) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw92,![pw107,pw108,pw109,pw110]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010110 : Fin 3 → ℚ := ![(-467515/1048576:ℚ), (1097209/2097152:ℚ), (-8303597/8388608:ℚ)]

private def mixed_010110 : ℚ := (467573/1048576:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw82,pw32,pw69] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def pw111 := cornerPower qLo qHi (33008219/33554432:ℚ) (9743224398698,9743224398703) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (34100645/33554432:ℚ) (10259232441622,10259232441627) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16231003/33554432:ℚ) (3162974143763,3162974143791) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw111,pw112,pw113,pw113]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw100.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_010111 : Fin 3 → ℚ := ![(-272717/2097152:ℚ), (1298925/4194304:ℚ), (-13920715/16777216:ℚ)]

private def mixed_010111 : ℚ := (26031/1048576:ℚ)

private def form_010111 : CornerBilinear := cornerBilinearOf 2 shift_010111 mixed_010111

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111) (cross:=mixed_010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111) (ps:=profiles) box_010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw79,pw114,pw115] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private def pw116 := cornerPower qLo qHi (23850881/33554432:ℚ) (5821521362100,5821521362125) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (18092159/33554432:ℚ) (3756805912440,3756805912468) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7073665/33554432:ℚ) (848004758492,848004758509) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32239489/33554432:ℚ) (9386037606174,9386037606181) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (7302791/8388608:ℚ) (8027561236040,8027561236055) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3182969/8388608:ℚ) (2152566900906,2152566900931) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (1011335/8388608:ℚ) (349739428923,349739428934) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw120,pw121,pw122,pw120]⟩

private def gap13Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-9069/32768:ℚ), (1341061/4194304:ℚ), (-3735247/4194304:ℚ)]

private def mixed_011000 : ℚ := (-5147/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt24 pt8 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw123,pw56,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw124 := cornerPower qLo qHi (4001109/4194304:ℚ) (9279845076079,9279845076087) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2290347/4194304:ℚ) (3832987841538,3832987841566) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (855381/4194304:ℚ) (804605337855,804605337872) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2952533/4194304:ℚ) (5732558082216,5732558082240) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw124,pw125,pw126,pw127]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-12837/32768:ℚ), (1873753/4194304:ℚ), (-967105/1048576:ℚ)]

private def mixed_011001 : ℚ := (477157/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt17 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw31,pw57,pw128] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw129 := cornerPower qLo qHi (13802649/16777216:ℚ) (7339434805899,7339434805918) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (5071719/16777216:ℚ) (1501444950931,1501444950953) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1219737/16777216:ℚ) (156889392044,156889392052) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (15899801/16777216:ℚ) (9183868707836,9183868707844) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (3825521/4194304:ℚ) (8642713878834,8642713878845) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (893071/4194304:ℚ) (861516365460,861516365477) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (155505/4194304:ℚ) (53957586580,53957586585) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw133,pw134,pw135,pw133]⟩

private def gap15Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-498951/1048576:ℚ), (523645/1048576:ℚ), (-1971995/2097152:ℚ)]

private def mixed_01101000 : ℚ := (12023/32768:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt27 pt12 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw57,pw78,pw137] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw138 := cornerPower qLo qHi (15924511/16777216:ℚ) (9206500713062,9206500713070) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (5047009/16777216:ℚ) (1489867145764,1489867145786) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1244447/16777216:ℚ) (161956704654,161956704662) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (13827359/16777216:ℚ) (7360271038424,7360271038443) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw138,pw139,pw140,pw141]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_01101001 : Fin 3 → ℚ := ![(-631365/1048576:ℚ), (606655/1048576:ℚ), (-3985495/4194304:ℚ)]

private def mixed_01101001 : ℚ := (90253/65536:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw142,pw68,pw128] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw143 := cornerPower qLo qHi (31278891/33554432:ℚ) (8946660345565,8946660345574) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2275541/33554432:ℚ) (140510713721,140510713728) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (178389/33554432:ℚ) (2484220274,2484220277) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (33376043/33554432:ℚ) (9915868072084,9915868072088) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw67,pw3,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (8018083/8388608:ℚ) (9309022107701,9309022107709) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1419101/8388608:ℚ) (598303489134,598303489148) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (153763/8388608:ℚ) (17667569586,17667569590) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (7493795/8388608:ℚ) (8362877039895,8362877039908) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw67,pw42,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw152.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(-772193/1048576:ℚ), (414079/524288:ℚ), (-4080611/4194304:ℚ)]

private def mixed_011010100 : ℚ := (352605/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw56,pw152,pw103] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw153 := cornerPower qLo qHi (15807335/16777216:ℚ) (9099361236532,9099361236540) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2018457/16777216:ℚ) (348585536605,348585536615) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (78695/16777216:ℚ) (2036960035,2036960039) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw153,pw154,pw155,pw153]⟩

private def pw156 := cornerPower qLo qHi (32007763/33554432:ℚ) (9279335491247,9279335491255) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1546669/33554432:ℚ) (76195861370,76195861375) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (498093/33554432:ℚ) (12647131428,12647131432) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (33056339/33554432:ℚ) (9765746573397,9765746573402) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw151,pw3,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (16255737/16777216:ℚ) (9511851075201,9511851075207) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1570055/16777216:ℚ) (234089862986,234089862995) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2809/16777216:ℚ) (10349396,10349399) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (15731449/16777216:ℚ) (9030222367618,9030222367627) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw151,pw67,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw165 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw165.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw151.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw151 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-25573/65536:ℚ), (376933/1048576:ℚ), (-15959419/16777216:ℚ)]

private def mixed_01101010100 : ℚ := (-41983/8192:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw165,pw82] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw166 := cornerPower qLo qHi (32309591/33554432:ℚ) (9418405882294,9418405882301) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (2293417/33554432:ℚ) (142264229770,142264229777) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (196265/33554432:ℚ) (2890187943,2890187946) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw166,pw167,pw168,pw166]⟩

private def pw169 := cornerPower qLo qHi (33094855/33554432:ℚ) (9783787499149,9783787499154) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1508153/33554432:ℚ) (73210421532,73210421538) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (459577/33554432:ℚ) (11132537857,11132537861) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (32046279/33554432:ℚ) (9297039618491,9297039618499) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw151,![pw169,pw170,pw171,pw172]⟩

private def gap20Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw164.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw164 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010 : Fin 3 → ℚ := ![(-85697/524288:ℚ), (47181/524288:ℚ), (-3960133/4194304:ℚ)]

private def mixed_011010101010 : ℚ := (-175279/16384:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt15 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw165,pw82] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw173 := cornerPower qLo qHi (33436129/33554432:ℚ) (9944176564260,9944176564263) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2215455/33554432:ℚ) (134675758668,134675758674) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (118303/33554432:ℚ) (1295617108,1295617111) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (31338977/33554432:ℚ) (8973915319001,8973915319011) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw173,pw174,pw175,pw176]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw165.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw165 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-121585/524288:ℚ), (91507/262144:ℚ), (-15976365/16777216:ℚ)]

private def mixed_011010101011 : ℚ := (-139391/16384:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw165,pw128] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw177 := cornerPower qLo qHi (32849125/33554432:ℚ) (9668898471611,9668898471616) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (4899611/33554432:ℚ) (473831461157,473831461169) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (343269/33554432:ℚ) (7010384954,7010384958) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (29703397/33554432:ℚ) (8243015321636,8243015321650) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw151,pw42,![pw177,pw178,pw179,pw180]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw152.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-492527/524288:ℚ), (103867/131072:ℚ), (-8206711/8388608:ℚ)]

private def mixed_01101010110 : ℚ := (120011/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw46,pw165,pw128] (by decide +kernel) (gx:=gap18Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw181 := cornerPower qLo qHi (33001947/33554432:ℚ) (9740290254071,9740290254076) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2649637/33554432:ℚ) (178845566638,178845566646) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (28197/33554432:ℚ) (133466832,133466835) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (31429083/33554432:ℚ) (9014844661918,9014844661927) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw164,pw67,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (33254009/33554432:ℚ) (9858465571816,9858465571820) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (4494727/33554432:ℚ) (413289070715,413289070727) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (223865/33554432:ℚ) (3560378234,3560378237) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (29583993/33554432:ℚ) (8190557934773,8190557934787) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw164,pw42,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw190 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw190.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw190 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011010101110 : Fin 3 → ℚ := ![(-156959/131072:ℚ), (882103/1048576:ℚ), (-16548731/16777216:ℚ)]

private def mixed_011010101110 : ℚ := (85589/16384:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw191,pw165,pw128] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010101111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw192 := cornerPower qLo qHi (16610575/16777216:ℚ) (9843030342054,9843030342058) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4360945/16777216:ℚ) (1181887591748,1181887591768) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (881935/16777216:ℚ) (93839117200,93839117206) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (13464847/16777216:ℚ) (7056783638639,7056783638658) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw67,pw15,![pw192,pw193,pw194,pw195]⟩

private def shift_011010110 : Fin 3 → ℚ := ![(-64453/131072:ℚ), (522185/1048576:ℚ), (-7855249/8388608:ℚ)]

private def mixed_011010110 : ℚ := (24009/32768:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt31 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw57,pw78,pw136] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def pw196 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (30598529/33554432:ℚ) (8640190007340,8640190007351) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (15538815/33554432:ℚ) (2951863863250,2951863863277) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (5432705/33554432:ℚ) (558105919645,558105919659) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (26404225/33554432:ℚ) (6839788978245,6839788978265) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw196,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (33172415/33554432:ℚ) (9820153940842,9820153940846) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (12964929/33554432:ℚ) (2215351198818,2215351198843) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3812287/33554432:ℚ) (318347174409,318347174419) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (24783807/33554432:ℚ) (6186537720535,6186537720558) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw42,pw196,![pw201,pw202,pw203,pw204]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_01101100 : Fin 3 → ℚ := ![(-334325/1048576:ℚ), (837731/2097152:ℚ), (-7595411/8388608:ℚ)]

private def mixed_01101100 : ℚ := (15993/65536:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt42 pt29 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw205,pw46,pw101] (by decide +kernel) (gx:=gap5Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw206 := cornerPower qLo qHi (14770607/16777216:ℚ) (8171794058433,8171794058447) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (10395217/16777216:ℚ) (4682825262464,4682825262491) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (4284847/16777216:ℚ) (1149366870149,1149366870169) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (12673455/16777216:ℚ) (6410798863327,6410798863349) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw196,pw7,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (32446135/33554432:ℚ) (9481570478424,9481570478430) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (26274121/33554432:ℚ) (6786449084408,6786449084429) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (11474615/33554432:ℚ) (1825529358138,1825529358162) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (19863223/33554432:ℚ) (4356159409844,4356159409872) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw196,pw92,![pw210,pw211,pw212,pw213]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw45.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-189269/1048576:ℚ), (344929/1048576:ℚ), (-7190613/8388608:ℚ)]

private def mixed_0111000 : ℚ := (30111/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw128,pw101,pw142,pw44] (by decide +kernel) (gx:=gap26Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0111001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_0.horizontal.Contains x := hx
  have hY : box_0.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin4P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin4P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def box_11000000001001000 : RayRectangle := ⟨⟨(1/32:ℚ),(5/128:ℚ)⟩,⟨(1/128:ℚ),(3/256:ℚ)⟩⟩

private def box_110000000010010000 : RayRectangle := box_11000000001001000.half false false

private def pw0 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (16639089/16777216:ℚ) (9869824445984,9869824445988) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (269199/16777216:ℚ) (14307134793,14307134797) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (662415/16777216:ℚ) (59616009076,59616009081) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15983729/16777216:ℚ) (9260822377771,9260822377779) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (16707431/16777216:ℚ) (9934153575348,9934153575352) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (266393/16777216:ℚ) (14071489964,14071489968) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (594073/16777216:ℚ) (50166000485,50166000490) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (15986535/16777216:ℚ) (9263399294610,9263399294617) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1043749/1048576:ℚ) (9927136358238,9927136358241) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (13019/1048576:ℚ) (9528535375,9528535378) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (41691/1048576:ℚ) (60279372432,60279372437) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (998693/1048576:ℚ) (9256560851975,9256560851982) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (33520671/33554432:ℚ) (9984057495057,9984057495060) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (426977/33554432:ℚ) (9907146817,9907146821) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1213409/33554432:ℚ) (51867094091,51867094096) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (31947807/33554432:ℚ) (9251801121892,9251801121899) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_110000000010010000 : Fin 3 → ℚ := ![(-11027/8192:ℚ), (-49749/16384:ℚ), (-7498789/8388608:ℚ)]

private def mixed_110000000010010000 : ℚ := (15981/256:ℚ)

private def form_110000000010010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010000 mixed_110000000010010000

private theorem check_110000000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010000) (cross:=mixed_110000000010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010000) (ps:=profiles) box_110000000010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_110000000010010001 : RayRectangle := box_11000000001001000.half false true

private def box_1100000000100100010 : RayRectangle := box_110000000010010001.half true false

private def pw26 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (33468185/33554432:ℚ) (9959291381572,9959291381575) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (413927/33554432:ℚ) (9431530085,9431530088) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1265895/33554432:ℚ) (55467695969,55467695974) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (31960857/33554432:ℚ) (9257791670821,9257791670829) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw11,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4187605/4194304:ℚ) (9974697344902,9974697344905) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (39467/4194304:ℚ) (6140321543,6140321547) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (170539/4194304:ℚ) (62456377329,62456377334) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3990997/4194304:ℚ) (9242700522830,9242700522838) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw31,pw1,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (524045/524288:ℚ) (9992654921080,9992654921083) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5363/524288:ℚ) (7009187347,7009187351) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (20723/524288:ℚ) (59718887715,59718887720) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (498445/524288:ℚ) (9230087865802,9230087865810) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw26,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (5/128:ℚ) pw40.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100010 : Fin 3 → ℚ := ![(-39011/16384:ℚ), (-153521/16384:ℚ), (-897229/1048576:ℚ)]

private def mixed_1100000000100100010 : ℚ := (30177/128:ℚ)

private def form_1100000000100100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100010 mixed_1100000000100100010

private theorem check_1100000000100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100010) (cross:=mixed_1100000000100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100010) (ps:=profiles) box_1100000000100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1100000000100100011 : RayRectangle := box_110000000010010001.half true true

private def box_11000000001001000110 : RayRectangle := box_1100000000100100011.half false false

private def pw42 := cornerPower qLo qHi (19/512:ℚ) (54036251293,54036251298) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (8378029/8388608:ℚ) (9980019172967,9980019172970) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (92499/8388608:ℚ) (7894999729,7894999733) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (321875/8388608:ℚ) (56975598072,56975598077) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7984813/8388608:ℚ) (9247874760913,9247874760921) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw42,pw26,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (33548759/33554432:ℚ) (9997320458997,9997320459000) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (398889/33554432:ℚ) (8894245635,8894245638) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1250857/33554432:ℚ) (54426967493,54426967498) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (31910359/33554432:ℚ) (9234618718339,9234618718347) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw42,pw6,![pw47,pw48,pw49,pw50]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (19/512:ℚ) pw40.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((19/512:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw51.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000110 : Fin 3 → ℚ := ![(-45189/16384:ℚ), (-76223/8192:ℚ), (-14211911/16777216:ℚ)]

private def mixed_11000000001001000110 : ℚ := (15843/64:ℚ)

private def form_11000000001001000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000110 mixed_11000000001001000110

private theorem check_11000000001001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000110) (cross:=mixed_11000000001001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000110) (ps:=profiles) box_11000000001001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000000001001000111 : RayRectangle := box_1100000000100100011.half false true

private def box_110000000010010001110 : RayRectangle := box_11000000001001000111.half true false

private def box_1100000000100100011100 : RayRectangle := box_110000000010010001110.half false false

private def pw52 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33530523/33554432:ℚ) (9988708803013,9988708803016) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (384357/33554432:ℚ) (8386173794,8386173797) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1269093/33554432:ℚ) (55689955584,55689955589) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31924891/33554432:ℚ) (9241285089626,9241285089634) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw42,pw52,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (39/1024:ℚ) (56307363301,56307363306) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16762791/16777216:ℚ) (9986375967319,9986375967322) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (178265/16777216:ℚ) (7444451722,7444451725) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (653401/16777216:ℚ) (58335348462,58335348467) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15959975/16777216:ℚ) (9239018269132,9239018269140) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw57,pw26,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (33544159/33554432:ℚ) (9995147925109,9995147925112) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (370721/33554432:ℚ) (7919533305,7919533309) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1288225/33554432:ℚ) (57026457347,57026457352) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (31905759/33554432:ℚ) (9232508896466,9232508896474) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw57,pw52,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (512/19:ℚ) (39239000164545,39239000165926) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (39/1024:ℚ) pw67.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((39/1024:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw51.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011100 : Fin 3 → ℚ := ![(2309/8192:ℚ), (4437/16384:ℚ), (-8051861/8388608:ℚ)]

private def mixed_1100000000100100011100 : ℚ := (-85/8:ℚ)

private def form_1100000000100100011100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011100 mixed_1100000000100100011100

private theorem check_1100000000100100011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011100) (cross:=mixed_1100000000100100011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011100) (ps:=profiles) box_1100000000100100011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1100000000100100011101 : RayRectangle := box_110000000010010001110.half false true

private def box_11000000001001000111010 : RayRectangle := box_1100000000100100011101.half true false

private def pw68 := cornerPower qLo qHi (21/2048:ℚ) (7036135556,7036135560) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8383723/8388608:ℚ) (9990771743083,9990771743086) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (90901/8388608:ℚ) (7679916995,7679916998) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (324373/8388608:ℚ) (57678017797,57678017802) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (7978219/8388608:ℚ) (9235773233139,9235773233147) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw57,pw68,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (33548277/33554432:ℚ) (9997092807056,9997092807059) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (350219/33554432:ℚ) (7236676409,7236676413) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1316875/33554432:ℚ) (59049642130,59049642135) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31893493/33554432:ℚ) (9226883880395,9226883880403) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw31,pw68,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower (2-qHi) (2-qLo) (1024/39:ℚ) (38818244432597,38818244433953) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (5/128:ℚ) pw77.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (21/2048:ℚ) pw51.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((21/2048:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000111010 : Fin 3 → ℚ := ![(2413/8192:ℚ), (2275/8192:ℚ), (-4027851/4194304:ℚ)]

private def mixed_11000000001001000111010 : ℚ := (-87/8:ℚ)

private def form_11000000001001000111010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000111010 mixed_11000000001001000111010

private theorem check_11000000001001000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000111010) (cross:=mixed_11000000001001000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000111010) (ps:=profiles) box_11000000001001000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt6 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11000000001001000111011 : RayRectangle := box_1100000000100100011101.half true true

private def box_110000000010010001110110 : RayRectangle := box_11000000001001000111011.half false false

private def pw79 := cornerPower qLo qHi (79/2048:ℚ) (57455813506,57455813511) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (16770803/16777216:ℚ) (9993942243999,9993942244002) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (178445/16777216:ℚ) (7456369254,7456369258) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (653581/16777216:ℚ) (58360821368,58360821373) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15951603/16777216:ℚ) (9231338022105,9231338022112) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw79,pw68,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (33550915/33554432:ℚ) (9998338776162,9998338776165) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (363965/33554432:ℚ) (7692005710,7692005713) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1297853/33554432:ℚ) (57703454872,57703454877) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31896131/33554432:ℚ) (9228093523510,9228093523518) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw79,pw52,![pw84,pw85,pw86,pw87]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (79/2048:ℚ) pw77.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((79/2048:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (2048/21:ℚ) (66919935408291,66919935411562) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (21/2048:ℚ) (11/1024:ℚ) pw88.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((21/2048:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(21/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001110110 : Fin 3 → ℚ := ![(295/1024:ℚ), (2201/8192:ℚ), (-16108173/16777216:ℚ)]

private def mixed_110000000010010001110110 : ℚ := (-21/2:ℚ)

private def form_110000000010010001110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001110110 mixed_110000000010010001110110

private theorem check_110000000010010001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001110110) (cross:=mixed_110000000010010001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001110110) (ps:=profiles) box_110000000010010001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110000000010010001110111 : RayRectangle := box_11000000001001000111011.half false true

private def box_1100000000100100011101110 : RayRectangle := box_110000000010010001110111.half true false

private def pw89 := cornerPower qLo qHi (43/4096:ℚ) (7303502655,7303502658) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16773133/16777216:ℚ) (9996143018458,9996143018461) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (180211/16777216:ℚ) (7573666087,7573666090) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (651251/16777216:ℚ) (58031406197,58031406202) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15949837/16777216:ℚ) (9229718242416,9229718242424) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw79,pw89,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (33552959/33554432:ℚ) (9999304229083,9999304229086) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (353729/33554432:ℚ) (7351967303,7351967306) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1312193/33554432:ℚ) (58717234454,58717234459) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31889983/33554432:ℚ) (9225274476318,9225274476326) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw31,pw89,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (2048/79:ℚ) (38613547254707,38613547256050) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (79/2048:ℚ) (5/128:ℚ) pw98.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((79/2048:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(79/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (21/2048:ℚ) (43/4096:ℚ) pw88.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((21/2048:ℚ):ℝ) ((43/4096:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(21/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011101110 : Fin 3 → ℚ := ![(2445/8192:ℚ), (587/2048:ℚ), (-16114657/16777216:ℚ)]

private def mixed_1100000000100100011101110 : ℚ := (-11:ℚ)

private def form_1100000000100100011101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011101110 mixed_1100000000100100011101110

private theorem check_1100000000100100011101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011101110) (cross:=mixed_1100000000100100011101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011101110) (ps:=profiles) box_1100000000100100011101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1100000000100100011101111 : RayRectangle := box_110000000010010001110111.half true true

private theorem check_1100000000100100011101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011101111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100011101111) (main:=2) ![⟨(58033242226,58033242231),
    (1489487418515,1489487418570),
    (1500487660462,1500487660517)⟩,⟨(7438561764,7438561767),
    (695701090255,695701090292),
    (705120074066,705120074103)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9227828020634,9227828020642),
    (9705577211643,9705577211652),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110111 :=
  adaptiveCornerCheck_split box_110000000010010001110111 true check_1100000000100100011101110 check_1100000000100100011101111

private theorem check_11000000001001000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111011 :=
  adaptiveCornerCheck_split box_11000000001001000111011 false check_110000000010010001110110 check_110000000010010001110111

private theorem check_1100000000100100011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011101 :=
  adaptiveCornerCheck_split box_1100000000100100011101 true check_11000000001001000111010 check_11000000001001000111011

private theorem check_110000000010010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001110 :=
  adaptiveCornerCheck_split box_110000000010010001110 false check_1100000000100100011100 check_1100000000100100011101

private def box_110000000010010001111 : RayRectangle := box_11000000001001000111.half true true

private def box_1100000000100100011110 : RayRectangle := box_110000000010010001111.half false false

private def box_11000000001001000111100 : RayRectangle := box_1100000000100100011110.half true false

private def box_110000000010010001111000 : RayRectangle := box_11000000001001000111100.half false false

private def pw100 := cornerPower qLo qHi (23/2048:ℚ) (8127439668,8127439671) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (16769831/16777216:ℚ) (9993024205547,9993024205550) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (195801/16777216:ℚ) (8638096922,8638096925) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (629977/16777216:ℚ) (55055670508,55055670513) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (15958823/16777216:ℚ) (9237961315536,9237961315544) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw42,pw100,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (77/2048:ℚ) (55167493870,55167493875) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16768681/16777216:ℚ) (9991938089139,9991938089143) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (188759/16777216:ℚ) (8150902487,8150902491) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (639319/16777216:ℚ) (56355277246,56355277251) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (15957673/16777216:ℚ) (9236906241442,9236906241449) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw105,pw52,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (33546543/33554432:ℚ) (9996273842657,9996273842660) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (384721/33554432:ℚ) (8398765068,8398765072) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1269457/33554432:ℚ) (55715274215,55715274220) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31908143/33554432:ℚ) (9233602312374,9233602312382) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw105,pw100,![pw110,pw111,pw112,pw113]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (77/2048:ℚ) pw67.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((77/2048:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (1024/11:ℚ) (65640268713180,65640268716355) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (23/2048:ℚ) pw114.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((23/2048:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111000 : Fin 3 → ℚ := ![(2277/8192:ℚ), (2245/8192:ℚ), (-16102709/16777216:ℚ)]

private def mixed_110000000010010001111000 : ℚ := (-21/2:ℚ)

private def form_110000000010010001111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111000 mixed_110000000010010001111000

private theorem check_110000000010010001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111000) (cross:=mixed_110000000010010001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111000) (ps:=profiles) box_110000000010010001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110000000010010001111001 : RayRectangle := box_11000000001001000111100.half false true

private def pw115 := cornerPower qLo qHi (16776691/16777216:ℚ) (9999504031122,9999504031125) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (188941/16777216:ℚ) (8163362281,8163362284) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (639501/16777216:ℚ) (56380707079,56380707084) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (15949299/16777216:ℚ) (9229224808295,9229224808303) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw57,pw100,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower (2-qHi) (2-qLo) (2048/77:ℚ) (39026689191553,39026689192921) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (77/2048:ℚ) (39/1024:ℚ) pw119.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((77/2048:ℚ):ℝ) ((39/1024:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(77/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111001 : Fin 3 → ℚ := ![(2319/8192:ℚ), (2245/8192:ℚ), (-16105943/16777216:ℚ)]

private def mixed_110000000010010001111001 : ℚ := (-21/2:ℚ)

private def form_110000000010010001111001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111001 mixed_110000000010010001111001

private theorem check_110000000010010001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111001) (cross:=mixed_110000000010010001111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111001) (ps:=profiles) box_110000000010010001111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt11 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11000000001001000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111100 :=
  adaptiveCornerCheck_split box_11000000001001000111100 false check_110000000010010001111000 check_110000000010010001111001

private def box_11000000001001000111101 : RayRectangle := box_1100000000100100011110.half true true

private def box_110000000010010001111010 : RayRectangle := box_11000000001001000111101.half false false

private def box_1100000000100100011110100 : RayRectangle := box_110000000010010001111010.half true false

private def pw120 := cornerPower qLo qHi (47/4096:ℚ) (8409251583,8409251587) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4193027/4194304:ℚ) (9995174844571,9995174844574) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (49405/4194304:ℚ) (8765632630,8765632634) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (156925/4194304:ℚ) (54740605772,54740605777) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3989251/4194304:ℚ) (9236292484018,9236292484026) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw42,pw120,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (33551117/33554432:ℚ) (9998434186318,9998434186321) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (388339/33554432:ℚ) (8524295338,8524295341) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1264883/33554432:ℚ) (55397430755,55397430759) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31904525/33554432:ℚ) (9231942944083,9231942944091) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw105,pw120,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (2048/23:ℚ) (64440364297757,64440364300844) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (23/2048:ℚ) (47/4096:ℚ) pw129.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((23/2048:ℚ):ℝ) ((47/4096:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(23/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100011110100 : Fin 3 → ℚ := ![(2231/8192:ℚ), (531/2048:ℚ), (-8049963/8388608:ℚ)]

private def mixed_1100000000100100011110100 : ℚ := (-10:ℚ)

private def form_1100000000100100011110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100011110100 mixed_1100000000100100011110100

private theorem check_1100000000100100011110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100011110100) (cross:=mixed_1100000000100100011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100011110100) (ps:=profiles) box_1100000000100100011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000100100011110101 : RayRectangle := box_110000000010010001111010.half true true

private def box_11000000001001000111101010 : RayRectangle := box_1100000000100100011110101.half false false

private def pw130 := cornerPower qLo qHi (153/4096:ℚ) (54600791312,54600791317) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4193459/4194304:ℚ) (9996807064069,9996807064072) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (48973/4194304:ℚ) (8644460811,8644460814) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (157517/4194304:ℚ) (55068275893,55068275898) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3988659/4194304:ℚ) (9234120142203,9234120142211) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw130,pw120,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (33552225/33554432:ℚ) (9998957531169,9998957531172) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (395423/33554432:ℚ) (8772066189,8772066192) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1255583/33554432:ℚ) (54753253604,54753253609) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (31905633/33554432:ℚ) (9232451108197,9232451108205) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw130,pw6,![pw135,pw136,pw137,pw138]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (153/4096:ℚ) pw67.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((153/4096:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (4096/47:ℚ) (63867736638774,63867736641819) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (47/4096:ℚ) (3/256:ℚ) pw139.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((47/4096:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(47/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000111101010 : Fin 3 → ℚ := ![(555/2048:ℚ), (1073/4096:ℚ), (-16099607/16777216:ℚ)]

private def mixed_11000000001001000111101010 : ℚ := (-10:ℚ)

private def form_11000000001001000111101010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000111101010 mixed_11000000001001000111101010

private theorem check_11000000001001000111101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000111101010) (cross:=mixed_11000000001001000111101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000111101010) (ps:=profiles) box_11000000001001000111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt8 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11000000001001000111101011 : RayRectangle := box_1100000000100100011110101.half false true

private def box_110000000010010001111010110 : RayRectangle := box_11000000001001000111101011.half true false

private def pw140 := cornerPower qLo qHi (95/8192:ℚ) (8551483060,8551483063) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33549949/33554432:ℚ) (9997882512439,9997882512442) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (393603/33554432:ℚ) (8708159703,8708159706) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1257859/33554432:ℚ) (54910646776,54910646781) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (31907453/33554432:ℚ) (9233285840607,9233285840615) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw130,pw140,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (4194175/4194304:ℚ) (9999512533369,9999512533372) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (48769/4194304:ℚ) (8587457430,8587457434) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (157825/4194304:ℚ) (55239038191,55239038196) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (3987839/4194304:ℚ) (9231111466767,9231111466775) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw105,pw140,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower (2-qHi) (2-qLo) (4096/153:ℚ) (39132353780174,39132353781549) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (153/4096:ℚ) (77/2048:ℚ) pw149.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((153/4096:ℚ):ℝ) ((77/2048:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(153/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (47/4096:ℚ) (95/8192:ℚ) pw139.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((47/4096:ℚ):ℝ) ((95/8192:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(47/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111010110 : Fin 3 → ℚ := ![(1215/4096:ℚ), (689/2048:ℚ), (-16115625/16777216:ℚ)]

private def mixed_110000000010010001111010110 : ℚ := (-12:ℚ)

private def form_110000000010010001111010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111010110 mixed_110000000010010001111010110

private theorem check_110000000010010001111010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111010110) (cross:=mixed_110000000010010001111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111010110) (ps:=profiles) box_110000000010010001111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110000000010010001111010111 : RayRectangle := box_11000000001001000111101011.half true true

private theorem check_110000000010010001111010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111010111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010001111010111) (main:=2) ![⟨(54883872640,54883872645),
    (1461730988369,1461730988424),
    (1467312044798,1467312044852)⟩,⟨(8622928477,8622928480),
    (737407886722,737407886760),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9232524031511,9232524031519),
    (9708494371681,9708494371689),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001000111101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101011 :=
  adaptiveCornerCheck_split box_11000000001001000111101011 true check_110000000010010001111010110 check_110000000010010001111010111

private theorem check_1100000000100100011110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110101 :=
  adaptiveCornerCheck_split box_1100000000100100011110101 false check_11000000001001000111101010 check_11000000001001000111101011

private theorem check_110000000010010001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111010 :=
  adaptiveCornerCheck_split box_110000000010010001111010 true check_1100000000100100011110100 check_1100000000100100011110101

private def box_110000000010010001111011 : RayRectangle := box_11000000001001000111101.half false true

private def box_1100000000100100011110110 : RayRectangle := box_110000000010010001111011.half true false

private def box_11000000001001000111101100 : RayRectangle := box_1100000000100100011110110.half false false

private def box_110000000010010001111011000 : RayRectangle := box_11000000001001000111101100.half true false

private def pw151 := cornerPower qLo qHi (93/8192:ℚ) (8267902477,8267902481) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33548831/33554432:ℚ) (9997354465260,9997354465263) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (386529/33554432:ℚ) (8461409591,8461409595) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1267169/33554432:ℚ) (55556199105,55556199110) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (31906335/33554432:ℚ) (9232773073112,9232773073120) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw105,pw151,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (155/4096:ℚ) (55736353129,55736353133) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (33549967/33554432:ℚ) (9997891014178,9997891014181) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (381297/33554432:ℚ) (8280600053,8280600057) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1274225/33554432:ℚ) (56047312451,56047312456) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31903375/33554432:ℚ) (9231415528349,9231415528357) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw156,pw100,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (33552261/33554432:ℚ) (9998974535323,9998974535326) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (383099/33554432:ℚ) (8342711508,8342711511) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (1271931/33554432:ℚ) (55887469945,55887469950) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (31901573/33554432:ℚ) (9230589113190,9230589113198) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw156,pw151,![pw161,pw162,pw163,pw164]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (77/2048:ℚ) (155/4096:ℚ) pw119.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((77/2048:ℚ):ℝ) ((155/4096:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(77/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (23/2048:ℚ) (93/8192:ℚ) pw129.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((23/2048:ℚ):ℝ) ((93/8192:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(23/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010001111011000 : Fin 3 → ℚ := ![(153/512:ℚ), (171/512:ℚ), (-16116543/16777216:ℚ)]

private def mixed_110000000010010001111011000 : ℚ := (-12:ℚ)

private def form_110000000010010001111011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010001111011000 mixed_110000000010010001111011000

private theorem check_110000000010010001111011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010001111011000) (cross:=mixed_110000000010010001111011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010001111011000) (ps:=profiles) box_110000000010010001111011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110000000010010001111011001 : RayRectangle := box_11000000001001000111101100.half true true

private theorem check_110000000010010001111011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111011001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010001111011001) (main:=2) ![⟨(55451654275,55451654280),
    (1467312044798,1467312044852),
    (1472878080131,1472878080185)⟩,⟨(8338466490,8338466493),
    (728286635544,728286635582),
    (732857329594,732857329632)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9232524031511,9232524031519),
    (9708494371681,9708494371689),
    (9710681833643,9710681833651)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001000111101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101100 :=
  adaptiveCornerCheck_split box_11000000001001000111101100 true check_110000000010010001111011000 check_110000000010010001111011001

private def box_11000000001001000111101101 : RayRectangle := box_1100000000100100011110110.half false true

private theorem check_11000000001001000111101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001000111101101) (main:=2) ![(5563/1048576:ℚ), (199/262144:ℚ), (1:ℚ)] ![(371/65536:ℚ), (889/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100011110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110110 :=
  adaptiveCornerCheck_split box_1100000000100100011110110 false check_11000000001001000111101100 check_11000000001001000111101101

private def box_1100000000100100011110111 : RayRectangle := box_110000000010010001111011.half true true

private theorem check_1100000000100100011110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100011110111) (main:=2) ![(2753/524288:ℚ), (103/131072:ℚ), (1:ℚ)] ![(371/65536:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111011 :=
  adaptiveCornerCheck_split box_110000000010010001111011 true check_1100000000100100011110110 check_1100000000100100011110111

private theorem check_11000000001001000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111101 :=
  adaptiveCornerCheck_split box_11000000001001000111101 false check_110000000010010001111010 check_110000000010010001111011

private theorem check_1100000000100100011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011110 :=
  adaptiveCornerCheck_split box_1100000000100100011110 true check_11000000001001000111100 check_11000000001001000111101

private def box_1100000000100100011111 : RayRectangle := box_110000000010010001111.half false true

private def box_11000000001001000111110 : RayRectangle := box_1100000000100100011111.half true false

private def box_110000000010010001111100 : RayRectangle := box_11000000001001000111110.half false false

private def box_1100000000100100011111000 : RayRectangle := box_110000000010010001111100.half true false

private def box_11000000001001000111110000 : RayRectangle := box_1100000000100100011111000.half false false

private def pw165 := cornerPower qLo qHi (45/4096:ℚ) (7849188942,7849188945) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (4193597/4194304:ℚ) (9997328488250,9997328488253) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (46787/4194304:ℚ) (8040919423,8040919426) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (160451/4194304:ℚ) (56702857863,56702857868) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3987773/4194304:ℚ) (9230869320820,9230869320828) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw57,pw165,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (157/4096:ℚ) (56880518654,56880518659) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (16773771/16777216:ℚ) (9996745665143,9996745665147) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (183669/16777216:ℚ) (7805295138,7805295142) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (646517/16777216:ℚ) (57364235937,57364235942) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (15950475/16777216:ℚ) (9230303405534,9230303405542) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw170,pw52,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (16776085/16777216:ℚ) (9998931552621,9998931552624) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (185451/16777216:ℚ) (7925662621,7925662624) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (644203/16777216:ℚ) (57039157241,57039157246) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15948693/16777216:ℚ) (9228669018698,9228669018705) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw170,pw165,![pw175,pw176,pw177,pw178]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (39/1024:ℚ) (157/4096:ℚ) pw77.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((39/1024:ℚ):ℝ) ((157/4096:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(39/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (45/4096:ℚ) pw114.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((45/4096:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000111110000 : Fin 3 → ℚ := ![(1197/4096:ℚ), (1195/4096:ℚ), (-16111551/16777216:ℚ)]

private def mixed_11000000001001000111110000 : ℚ := (-11:ℚ)

private def form_11000000001001000111110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000111110000 mixed_11000000001001000111110000

private theorem check_11000000001001000111110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000111110000) (cross:=mixed_11000000001001000111110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000111110000) (ps:=profiles) box_11000000001001000111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw21,pw24,pw25] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11000000001001000111110001 : RayRectangle := box_1100000000100100011111000.half false true

private theorem check_11000000001001000111110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001000111110001) (main:=2) ![(2839/524288:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(6057/1048576:ℚ), (415/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111000 :=
  adaptiveCornerCheck_split box_1100000000100100011111000 false check_11000000001001000111110000 check_11000000001001000111110001

private def box_1100000000100100011111001 : RayRectangle := box_110000000010010001111100.half true true

private theorem check_1100000000100100011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100100011111001) (main:=2) ![(5621/1048576:ℚ), (769/1048576:ℚ), (1:ℚ)] ![(6057/1048576:ℚ), (859/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010001111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111100 :=
  adaptiveCornerCheck_split box_110000000010010001111100 true check_1100000000100100011111000 check_1100000000100100011111001

private def box_110000000010010001111101 : RayRectangle := box_11000000001001000111110.half false true

private theorem check_110000000010010001111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010001111101) (main:=2) ![(717/131072:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (859/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111110 :=
  adaptiveCornerCheck_split box_11000000001001000111110 false check_110000000010010001111100 check_110000000010010001111101

private def box_11000000001001000111111 : RayRectangle := box_1100000000100100011111.half true true

private theorem check_11000000001001000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001000111111) (main:=2) ![(5621/1048576:ℚ), (199/262144:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100100011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011111 :=
  adaptiveCornerCheck_split box_1100000000100100011111 true check_11000000001001000111110 check_11000000001001000111111

private theorem check_110000000010010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001111 :=
  adaptiveCornerCheck_split box_110000000010010001111 false check_1100000000100100011110 check_1100000000100100011111

private theorem check_11000000001001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000111 :=
  adaptiveCornerCheck_split box_11000000001001000111 true check_110000000010010001110 check_110000000010010001111

private theorem check_1100000000100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011 :=
  adaptiveCornerCheck_split box_1100000000100100011 false check_11000000001001000110 check_11000000001001000111

private theorem check_110000000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001 :=
  adaptiveCornerCheck_split box_110000000010010001 true check_1100000000100100010 check_1100000000100100011

private theorem check_11000000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000 :=
  adaptiveCornerCheck_split box_11000000001001000 false check_110000000010010000 check_110000000010010001

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) (hy : ((1/128:ℚ):ℝ)≤y ∧ y≤((3/256:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000000001001000.horizontal.Contains x := hx
  have hY : box_11000000001001000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000000001001000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin4P2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin4P3

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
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

private def box_11000000001000 : RayRectangle := ⟨⟨(1/32:ℚ),(1/16:ℚ)⟩,⟨(0:ℚ),(1/128:ℚ)⟩⟩

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half true false

private def box_11000000001000000 : RayRectangle := box_1100000000100000.half false false

private def pw0 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33120517/33554432:ℚ) (9795814421133,9795814421137) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (433915/33554432:ℚ) (10163507804,10163507808) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1482491/33554432:ℚ) (71245862447,71245862452) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32071941/33554432:ℚ) (9308842233978,9308842233986) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33193103/33554432:ℚ) (9829862569917,9829862569921) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (492401/33554432:ℚ) (12418829717,12418829720) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1409905/33554432:ℚ) (65796676187,65796676192) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (32013455/33554432:ℚ) (9281951071348,9281951071356) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16625595/16777216:ℚ) (9857141021034,9857141021038) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (151621/16777216:ℚ) (5759691099,5759691102) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (806981/16777216:ℚ) (81516726138,81516726144) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (15970235/16777216:ℚ) (9248433730685,9248433730693) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (16692789/16777216:ℚ) (9920358336007,9920358336010) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (149963/16777216:ℚ) (5660184933,5660184936) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (739787/16777216:ℚ) (71023801121,71023801126) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (15971893/16777216:ℚ) (9249955586776,9249955586784) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw20.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw21.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw21 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_11000000001000000 : Fin 3 → ℚ := ![(399/131072:ℚ), (120079/32768:ℚ), (-15820609/16777216:ℚ)]

private def mixed_11000000001000000 : ℚ := (-30901/256:ℚ)

private def form_11000000001000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000000 mixed_11000000001000000

private theorem check_11000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000000) (cross:=mixed_11000000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000000) (ps:=profiles) box_11000000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_11000000001000001 : RayRectangle := box_1100000000100000.half false true

private def pw25 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16712327/16777216:ℚ) (9938768013338,9938768013341) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (64889/16777216:ℚ) (1500377688,1500377691) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (851321/16777216:ℚ) (88728975437,88728975443) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15925895/16777216:ℚ) (9207768933089,9207768933097) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw25,pw1,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (8378291/8388608:ℚ) (9980513840916,9980513840919) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (43085/8388608:ℚ) (2352037391,2352037394) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (403533/8388608:ℚ) (81530335405,81530335411) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (7952307/8388608:ℚ) (9188275344854,9188275344863) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw25,pw6,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw34.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000001 : Fin 3 → ℚ := ![(-5299/16384:ℚ), (-149121/32768:ℚ), (-7803327/8388608:ℚ)]

private def mixed_11000000001000001 : ℚ := (22939/256:ℚ)

private def form_11000000001000001 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000001 mixed_11000000001000001

private theorem check_11000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000001) (cross:=mixed_11000000001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000001) (ps:=profiles) box_11000000001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_split box_1100000000100000 false check_11000000001000000 check_11000000001000001

private def box_1100000000100001 : RayRectangle := box_110000000010000.half true true

private def box_11000000001000010 : RayRectangle := box_1100000000100001.half false false

private def pw35 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (16639089/16777216:ℚ) (9869824445984,9869824445988) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (269199/16777216:ℚ) (14307134793,14307134797) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (662415/16777216:ℚ) (59616009076,59616009081) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (15983729/16777216:ℚ) (9260822377771,9260822377779) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (4187605/4194304:ℚ) (9974697344902,9974697344905) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (39467/4194304:ℚ) (6140321543,6140321547) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (170539/4194304:ℚ) (62456377329,62456377334) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3990997/4194304:ℚ) (9242700522830,9242700522838) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw11,pw35,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000010 : Fin 3 → ℚ := ![(-1951/8192:ℚ), (101209/65536:ℚ), (-3920415/4194304:ℚ)]

private def mixed_11000000001000010 : ℚ := (-30187/512:ℚ)

private def form_11000000001000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000010 mixed_11000000001000010

private theorem check_11000000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000010) (cross:=mixed_11000000001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000010) (ps:=profiles) box_11000000001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_11000000001000011 : RayRectangle := box_1100000000100001.half false true

private def box_110000000010000110 : RayRectangle := box_11000000001000011.half false false

private def box_1100000000100001100 : RayRectangle := box_110000000010000110.half true false

private def pw45 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33453249/33554432:ℚ) (9952247810843,9952247810846) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (297791/33554432:ℚ) (5596457366,5596457369) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1411903/33554432:ℚ) (65944521824,65944521830) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (31945921/33554432:ℚ) (9250935479697,9250935479705) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw11,pw45,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (33469435/33554432:ℚ) (9959880944309,9959880944313) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (216069/33554432:ℚ) (3365872344,3365872347) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (1526789/33554432:ℚ) (74649429867,74649429872) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (31896571/33554432:ℚ) (9228295289239,9228295289247) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw50,pw6,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (33510557/33554432:ℚ) (9979283323936,9979283323939) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (240483/33554432:ℚ) (3988279526,3988279529) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1485667/33554432:ℚ) (71487931365,71487931370) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31872157/33554432:ℚ) (9217102503992,9217102504000) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw50,pw45,![pw55,pw56,pw57,pw58]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw34.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw44.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100001100 : Fin 3 → ℚ := ![(-71419/65536:ℚ), (-300393/32768:ℚ), (-7551735/8388608:ℚ)]

private def mixed_1100000000100001100 : ℚ := (26549/128:ℚ)

private def form_1100000000100001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100001100 mixed_1100000000100001100

private theorem check_1100000000100001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100001100) (cross:=mixed_1100000000100001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100001100) (ps:=profiles) box_1100000000100001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100000000100001101 : RayRectangle := box_110000000010000110.half true true

private def box_11000000001000011010 : RayRectangle := box_1100000000100001101.half false false

private def pw60 := cornerPower qLo qHi (21/512:ℚ) (63325220020,63325220025) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (33486679/33554432:ℚ) (9968015394543,9968015394546) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (264361/33554432:ℚ) (4633916034,4633916038) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1444009/33554432:ℚ) (68337005480,68337005485) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (31913815/33554432:ℚ) (9236203953734,9236203953742) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw60,pw45,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (16763103/16777216:ℚ) (9986670570567,9986670570571) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (145185/16777216:ℚ) (5377027905,5377027908) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (702241/16777216:ℚ) (65396009174,65396009179) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (15943903/16777216:ℚ) (9224276331037,9224276331045) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw60,pw35,![pw65,pw66,pw67,pw68]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (21/512:ℚ) pw34.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((21/512:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw69.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011010 : Fin 3 → ℚ := ![(-12427/16384:ℚ), (-176103/32768:ℚ), (-3845205/4194304:ℚ)]

private def mixed_11000000001000011010 : ℚ := (126:ℚ)

private def form_11000000001000011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011010 mixed_11000000001000011010

private theorem check_11000000001000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011010) (cross:=mixed_11000000001000011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011010) (ps:=profiles) box_11000000001000011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt7 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11000000001000011011 : RayRectangle := box_1100000000100001101.half false true

private def pw70 := cornerPower qLo qHi (33550853/33554432:ℚ) (9998309491925,9998309491928) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (265723/33554432:ℚ) (4671812643,4671812646) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1445371/33554432:ℚ) (68439193955,68439193961) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (31846917/33554432:ℚ) (9205536304213,9205536304221) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw50,pw35,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (512/21:ℚ) (37642463667189,37642463668473) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (21/512:ℚ) (11/256:ℚ) pw74.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((21/512:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(21/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011011 : Fin 3 → ℚ := ![(11197/32768:ℚ), (4695/16384:ℚ), (-16137891/16777216:ℚ)]

private def mixed_11000000001000011011 : ℚ := (-769/64:ℚ)

private def form_11000000001000011011 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011011 mixed_11000000001000011011

private theorem check_11000000001000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011011) (cross:=mixed_11000000001000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011011) (ps:=profiles) box_11000000001000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1100000000100001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001101 :=
  adaptiveCornerCheck_split box_1100000000100001101 false check_11000000001000011010 check_11000000001000011011

private theorem check_110000000010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000110 :=
  adaptiveCornerCheck_split box_110000000010000110 true check_1100000000100001100 check_1100000000100001101

private def box_110000000010000111 : RayRectangle := box_11000000001000011.half false true

private def box_1100000000100001110 : RayRectangle := box_110000000010000111.half true false

private def box_11000000001000011100 : RayRectangle := box_1100000000100001110.half false false

private def pw75 := cornerPower qLo qHi (23/512:ℚ) (73146957020,73146957025) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33491715/33554432:ℚ) (9970391471135,9970391471138) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (193789/33554432:ℚ) (2832611530,2832611533) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1570045/33554432:ℚ) (78029166621,78029166626) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (31853315/33554432:ℚ) (9208467672895,9208467672903) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw75,pw6,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (33533667/33554432:ℚ) (9990193310745,9990193310748) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (217373/33554432:ℚ) (3398125116,3398125119) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1528093/33554432:ℚ) (74750506907,74750506912) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31829731/33554432:ℚ) (9197663908063,9197663908071) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw75,pw45,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower (2-qHi) (2-qLo) (256/11:ℚ) (36922651151188,36922651152430) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (23/512:ℚ) pw84.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((23/512:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000011100 : Fin 3 → ℚ := ![(3037/8192:ℚ), (4953/16384:ℚ), (-16156335/16777216:ℚ)]

private def mixed_11000000001000011100 : ℚ := (-415/32:ℚ)

private def form_11000000001000011100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000011100 mixed_11000000001000011100

private theorem check_11000000001000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000011100) (cross:=mixed_11000000001000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000011100) (ps:=profiles) box_11000000001000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000000001000011101 : RayRectangle := box_1100000000100001110.half false true

private def box_110000000010000111010 : RayRectangle := box_11000000001000011101.half true false

private def pw85 := cornerPower qLo qHi (5/1024:ℚ) (2170844415,2170844418) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33512801/33554432:ℚ) (9980342499753,9980342499756) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (205471/33554432:ℚ) (3107985649,3107985652) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1548959/33554432:ℚ) (76374747417,76374747422) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31841633/33554432:ℚ) (9203115596115,9203115596123) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw75,pw85,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (16767343/16777216:ℚ) (9990674471148,9990674471151) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (91793/16777216:ℚ) (2599901792,2599901795) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (796305/16777216:ℚ) (79814080945,79814080950) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15898991/16777216:ℚ) (9183127173071,9183127173079) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw25,pw85,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (512/23:ℚ) (36247704917512,36247704918714) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (23/512:ℚ) (3/64:ℚ) pw94.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((23/512:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(23/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (5/1024:ℚ) pw44.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((5/1024:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010000111010 : Fin 3 → ℚ := ![(13063/32768:ℚ), (2663/8192:ℚ), (-4044235/4194304:ℚ)]

private def mixed_110000000010000111010 : ℚ := (-109/8:ℚ)

private def form_110000000010000111010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000111010 mixed_110000000010000111010

private theorem check_110000000010000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000111010) (cross:=mixed_110000000010000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000111010) (ps:=profiles) box_110000000010000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt5 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110000000010000111011 : RayRectangle := box_11000000001000011101.half true true

private theorem check_110000000010000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010000111011) (main:=2) ![⟨(75683264261,75683264266),
    (1628314869340,1628314869397),
    (1669361864012,1669361864069)⟩,⟨(2524844014,2524844017),
    (444588936432,444588936460),
    (494625737483,494625737513)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9199670477971,9199670477979),
    (9688061168717,9688061168726),
    (9705577211643,9705577211652)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011101 :=
  adaptiveCornerCheck_split box_11000000001000011101 true check_110000000010000111010 check_110000000010000111011

private theorem check_1100000000100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001110 :=
  adaptiveCornerCheck_split box_1100000000100001110 false check_11000000001000011100 check_11000000001000011101

private def box_1100000000100001111 : RayRectangle := box_110000000010000111.half true true

private def box_11000000001000011110 : RayRectangle := box_1100000000100001111.half false false

private def box_110000000010000111100 : RayRectangle := box_11000000001000011110.half true false

private def box_1100000000100001111000 : RayRectangle := box_110000000010000111100.half false false

private def pw96 := cornerPower qLo qHi (7/1024:ℚ) (3700293352,3700293355) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33530807/33554432:ℚ) (9988842896422,9988842896425) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (253001/33554432:ℚ) (4322298593,4322298596) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1465417/33554432:ℚ) (69949715932,69949715937) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (31859639/33554432:ℚ) (9211365475519,9211365475527) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw50,pw96,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (45/1024:ℚ) (70642700489,70642700495) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16761105/16777216:ℚ) (9984784032185,9984784032188) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (114415/16777216:ℚ) (3686342612,3686342615) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (753391/16777216:ℚ) (73104966223,73104966228) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (15925521/16777216:ℚ) (9207426214094,9207426214102) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw101,pw45,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (16771329/16777216:ℚ) (9994439055565,9994439055568) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (120575/16777216:ℚ) (4005826331,4005826335) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (743167/16777216:ℚ) (71538807381,71538807386) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (15919361/16777216:ℚ) (9201782108064,9201782108072) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw101,pw96,![pw106,pw107,pw108,pw109]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (45/1024:ℚ) pw84.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((45/1024:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (7/1024:ℚ) pw69.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((7/1024:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100001111000 : Fin 3 → ℚ := ![(5919/16384:ℚ), (2423/8192:ℚ), (-16151381/16777216:ℚ)]

private def mixed_1100000000100001111000 : ℚ := (-99/8:ℚ)

private def form_1100000000100001111000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100001111000 mixed_1100000000100001111000

private theorem check_1100000000100001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100001111000) (cross:=mixed_1100000000100001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100001111000) (ps:=profiles) box_1100000000100001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1100000000100001111001 : RayRectangle := box_110000000010000111100.half false true

private theorem check_1100000000100001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100001111001) (main:=2) ![(7067/1048576:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(7709/1048576:ℚ), (49/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111100 :=
  adaptiveCornerCheck_split box_110000000010000111100 false check_1100000000100001111000 check_1100000000100001111001

private def box_110000000010000111101 : RayRectangle := box_11000000001000011110.half true true

private theorem check_110000000010000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010000111101) (main:=2) ![(6817/1048576:ℚ), (359/1048576:ℚ), (1:ℚ)] ![(7709/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011110 :=
  adaptiveCornerCheck_split box_11000000001000011110 true check_110000000010000111100 check_110000000010000111101

private def box_11000000001000011111 : RayRectangle := box_1100000000100001111.half false true

private theorem check_11000000001000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001000011111) (main:=2) ![(915/131072:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001111 :=
  adaptiveCornerCheck_split box_1100000000100001111 false check_11000000001000011110 check_11000000001000011111

private theorem check_110000000010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111 :=
  adaptiveCornerCheck_split box_110000000010000111 true check_1100000000100001110 check_1100000000100001111

private theorem check_11000000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011 :=
  adaptiveCornerCheck_split box_11000000001000011 false check_110000000010000110 check_110000000010000111

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_split box_1100000000100001 false check_11000000001000010 check_11000000001000011

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 true check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private def box_1100000000100010 : RayRectangle := box_110000000010001.half true false

private def box_11000000001000100 : RayRectangle := box_1100000000100010.half false false

private def box_110000000010001000 : RayRectangle := box_11000000001000100.half true false

private def box_1100000000100010000 : RayRectangle := box_110000000010001000.half true false

private def pw110 := cornerPower qLo qHi (33447157/33554432:ℚ) (9949375452419,9949375452423) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (140043/33554432:ℚ) (1692777892,1692777895) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1680139/33554432:ℚ) (86877506691,86877506697) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31841525/33554432:ℚ) (9203066121564,9203066121572) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw25,pw59,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (33492811/33554432:ℚ) (9970908611605,9970908611608) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (61621/33554432:ℚ) (460796397,460796400) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1896629/33554432:ℚ) (105277435010,105277435016) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (31657803/33554432:ℚ) (9119045725528,9119045725537) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw114,pw1,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (16758779/16777216:ℚ) (9982587957515,9982587957518) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (34821/16777216:ℚ) (559419929,559419932) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (935941/16777216:ℚ) (103108578158,103108578164) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (15824891/16777216:ℚ) (9115384015551,9115384015559) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw114,pw59,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw123.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/1024:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100010000 : Fin 3 → ℚ := ![(62915/131072:ℚ), (7345/16384:ℚ), (-507453/524288:ℚ)]

private def mixed_1100000000100010000 : ℚ := (-561/32:ℚ)

private def form_1100000000100010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100010000 mixed_1100000000100010000

private theorem check_1100000000100010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100010000) (cross:=mixed_1100000000100010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100010000) (ps:=profiles) box_1100000000100010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1100000000100010001 : RayRectangle := box_110000000010001000.half true true

private def pw124 := cornerPower qLo qHi (16734703/16777216:ℚ) (9959867266308,9959867266311) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (75281/16777216:ℚ) (1898686841,1898686845) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (828945/16777216:ℚ) (85061141522,85061141528) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (15915503/16777216:ℚ) (9198247862324,9198247862332) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw25,pw21,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (33541973/33554432:ℚ) (9994115560307,9994115560310) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (77995/33554432:ℚ) (669438986,669438989) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1847467/33554432:ℚ) (100985191407,100985191413) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (31641429/33554432:ℚ) (9111571319426,9111571319435) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw114,pw21,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (1024:ℚ) (177577266337523,177577266350649) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/1024:ℚ) (1/512:ℚ) pw132.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/1024:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100010001 : Fin 3 → ℚ := ![(62837/131072:ℚ), (7131/16384:ℚ), (-8119141/8388608:ℚ)]

private def mixed_1100000000100010001 : ℚ := (-1083/64:ℚ)

private def form_1100000000100010001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100010001 mixed_1100000000100010001

private theorem check_1100000000100010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100010001) (cross:=mixed_1100000000100010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100010001) (ps:=profiles) box_1100000000100010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt23 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_110000000010001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001000 :=
  adaptiveCornerCheck_split box_110000000010001000 true check_1100000000100010000 check_1100000000100010001

private def box_110000000010001001 : RayRectangle := box_11000000001000100.half true true

private def box_1100000000100010010 : RayRectangle := box_110000000010001001.half false false

private def box_11000000001000100100 : RayRectangle := box_1100000000100010010.half true false

private def pw133 := cornerPower qLo qHi (3/1024:ℚ) (966065892,966065895) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (16745703/16777216:ℚ) (9970245673284,9970245673287) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (80665/16777216:ℚ) (2118370077,2118370080) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (817945/16777216:ℚ) (83279069768,83279069774) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (15910119/16777216:ℚ) (9193316512547,9193316512555) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw25,pw133,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (33507715/33554432:ℚ) (9977941949583,9977941949586) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (112253/33554432:ℚ) (1192183244,1192183247) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1750653/33554432:ℚ) (92727090080,92727090086) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (31738243/33554432:ℚ) (9155797828693,9155797828702) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw138,pw21,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (33530703/33554432:ℚ) (9988793791716,9988793791719) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (122033/33554432:ℚ) (1360956968,1360956971) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1727665/33554432:ℚ) (90804651294,90804651300) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (31728463/33554432:ℚ) (9151326547173,9151326547182) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw138,pw133,![pw143,pw144,pw145,pw146]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw123.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (3/1024:ℚ) pw147.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((3/1024:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000100100 : Fin 3 → ℚ := ![(29203/65536:ℚ), (195/512:ℚ), (-8106097/8388608:ℚ)]

private def mixed_11000000001000100100 : ℚ := (-247/16:ℚ)

private def form_11000000001000100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000100100 mixed_11000000001000100100

private theorem check_11000000001000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000100100) (cross:=mixed_11000000001000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000100100) (ps:=profiles) box_11000000001000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11000000001000100101 : RayRectangle := box_1100000000100010010.half true true

private def box_110000000010001001010 : RayRectangle := box_11000000001000100101.half false false

private def pw148 := cornerPower qLo qHi (25/512:ℚ) (83481683694,83481683700) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1047235/1048576:ℚ) (9979737858209,9979737858212) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4413/1048576:ℚ) (1715305599,1715305603) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (52541/1048576:ℚ) (86973660790,86973660796) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (992963/1048576:ℚ) (9172525643649,9172525643657) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw148,pw133,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (16766873/16777216:ℚ) (9990230613355,9990230613359) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (75879/16777216:ℚ) (1922647286,1922647290) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (829543/16777216:ℚ) (85158420115,85158420121) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (15882137/16777216:ℚ) (9167702771525,9167702771533) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw148,pw6,![pw153,pw154,pw155,pw156]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (25/512:ℚ) pw123.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((25/512:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (1024/3:ℚ) (112554834485411,112554834492413) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/1024:ℚ) (1/256:ℚ) pw157.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/1024:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw157 (B:=(3/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010001001010 : Fin 3 → ℚ := ![(7029/16384:ℚ), (2929/8192:ℚ), (-4049969/4194304:ℚ)]

private def mixed_110000000010001001010 : ℚ := (-117/8:ℚ)

private def form_110000000010001001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010001001010 mixed_110000000010001001010

private theorem check_110000000010001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010001001010) (cross:=mixed_110000000010001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010001001010) (ps:=profiles) box_110000000010001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt5 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw20,pw23,pw24] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_110000000010001001011 : RayRectangle := box_11000000001000100101.half false true

private theorem check_110000000010001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001001011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010001001011) (main:=2) ![(8365/1048576:ℚ), (23/262144:ℚ), (1:ℚ)] ![(9361/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100101 :=
  adaptiveCornerCheck_split box_11000000001000100101 false check_110000000010001001010 check_110000000010001001011

private theorem check_1100000000100010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010010 :=
  adaptiveCornerCheck_split box_1100000000100010010 true check_11000000001000100100 check_11000000001000100101

private def box_1100000000100010011 : RayRectangle := box_110000000010001001.half false true

private theorem check_1100000000100010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100010011) (main:=2) ![(4453/524288:ℚ), (3/65536:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001001 :=
  adaptiveCornerCheck_split box_110000000010001001 false check_1100000000100010010 check_1100000000100010011

private theorem check_11000000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000100 :=
  adaptiveCornerCheck_split box_11000000001000100 true check_110000000010001000 check_110000000010001001

private def box_11000000001000101 : RayRectangle := box_1100000000100010.half false true

private theorem check_11000000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001000101) (main:=2) ![(2507/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010 :=
  adaptiveCornerCheck_split box_1100000000100010 false check_11000000001000100 check_11000000001000101

private def box_1100000000100011 : RayRectangle := box_110000000010001.half true true

private theorem check_1100000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100011) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9057494418250,9057494418259),
    (9582488958570,9582488958580),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_split box_110000000010001 true check_1100000000100010 check_1100000000100011

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/128:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000000001000.horizontal.Contains x := hx
  have hY : box_11000000001000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000000001000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin4P3
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG1RationalPack480Bin4Verified (x y : ℝ) (hr : ((((9/256:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((3/256:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((3/256:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/128:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (HlawkaHighG1RationalPack480Bin4P0.weights j i:ℝ))
      (fun k => (HlawkaHighG1RationalPack480Bin4P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr | hr | hr
  · exact HlawkaHighG1RationalPack480Bin4P0.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin4P1.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin4P2.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin4P3.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((9/256:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((3/256:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((5/128:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((3/256:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/128:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG1RationalPack480Bin4Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
