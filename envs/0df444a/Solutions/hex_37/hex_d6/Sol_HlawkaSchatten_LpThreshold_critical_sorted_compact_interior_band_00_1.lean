-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_00_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:18.152816+00:00
-- url     : https://prove2.me/submissions/a947b293-ba6e-41a4-9e06-20074f931e87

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

namespace HlawkaCompactBox00Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-420637/1048576:ℚ), (490549/4194304:ℚ), (91515/262144:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)] ![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)],
  cornerProfileOf 1 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)],
  cornerProfileOf 1 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)],
  cornerProfileOf 1 ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)] ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)] ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)] ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)] ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)],
  cornerProfileOf 1 ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)] ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (4903161/8388608:ℚ) (4269381436679,4269381436706) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (11874055/8388608:ℚ) (17345441285129,17345441285196) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3538129/8388608:ℚ) (2545492509257,2545492509284) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (7732433/8388608:ℚ) (8788888544894,8788888544905) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (9044783/8388608:ℚ) (11267857660954,11267857660966) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1964735/8388608:ℚ) (1001986703025,1001986703043) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (10618177/8388608:ℚ) (14529037915262,14529037915302) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (6159039/8388608:ℚ) (6128223161246,6128223161269) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (599703/8388608:ℚ) (152764830985,152764830993) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (4794007/8388608:ℚ) (4119722868325,4119722868352) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (7788905/8388608:ℚ) (8890840536030,8890840536040) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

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

private def pw16 := cornerPower qLo qHi (973691/8388608:ℚ) (329332136700,329332136711) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (9362299/8388608:ℚ) (11901206562721,11901206562737) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (7414917/8388608:ℚ) (8223789653363,8223789653377) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (2338723/8388608:ℚ) (1320698505128,1320698505149) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1855581/8388608:ℚ) (915201548692,915201548709) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6533027/8388608:ℚ) (6728402874426,6728402874447) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (6049885/8388608:ℚ) (5956978258772,5956978258795) (by decide +kernel)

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

private def pw23 := cornerPower qLo qHi (2855613/8388608:ℚ) (1812393632691,1812393632715) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (9147069/8388608:ℚ) (11470490704879,11470490704892) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (7630147/8388608:ℚ) (8605333495828,8605333495839) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (82813/8388608:ℚ) (6625411647,6625411651) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (6208643/8388608:ℚ) (6206634342365,6206634342388) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6374269/8388608:ℚ) (6471100486954,6471100486975) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (4111491/8388608:ℚ) (3229624874731,3229624874759) (by decide +kernel)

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

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def pw32 := cornerPower qLo qHi (2514355/8388608:ℚ) (1481314533411,1481314533433) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (9854387/8388608:ℚ) (12907787983132,12907787983158) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (6922829/8388608:ℚ) (7375715364247,7375715364265) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (43325/262144:ℚ) (576599386997,576599387011) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (239933/262144:ℚ) (8690770681229,8690770681240) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (218819/262144:ℚ) (7510207505617,7510207505634) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (108861/262144:ℚ) (2483540017873,2483540017899) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (522571/4194304:ℚ) (368449760187,368449760198) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (4192587/4194304:ℚ) (9993512499902,9993512499905) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (3147445/4194304:ℚ) (6343842539337,6343842539359) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1571147/4194304:ℚ) (2109131718747,2109131718772) (by decide +kernel)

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

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw47 := cornerPower qLo qHi (424071/8388608:ℚ) (88204401383,88204401389) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6915961/8388608:ℚ) (7364121084637,7364121084655) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5666951/8388608:ℚ) (5370525534599,5370525534624) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (3770233/8388608:ℚ) (2815192612339,2815192612366) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010101 : CornerCheck form profiles criticalQ box_0010101 :=
  cornerCheck_leaf box_0010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private def box_00101100 : RayRectangle := box_0010110.half true false

private def pw51 := cornerPower qLo qHi (1171863/4194304:ℚ) (1325179206049,1325179206070) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (5104023/4194304:ℚ) (13649676585342,13649676585373) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3284585/4194304:ℚ) (6787496734000,6787496734021) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw51,pw52,pw53,pw51]⟩

private def pw54 := cornerPower qLo qHi (874513/8388608:ℚ) (277771617116,277771617126) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8738833/8388608:ℚ) (10669757386714,10669757386721) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (5941231/8388608:ℚ) (5788303317918,5788303317943) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (2971665/8388608:ℚ) (1930514952039,1930514952064) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw35,pw45,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw59.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101100 : CornerCheck form profiles criticalQ box_00101100 :=
  cornerCheck_leaf box_00101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00101101 : RayRectangle := box_0010110.half true true

private def box_001011010 : RayRectangle := box_00101101.half false false

private def box_0010110100 : RayRectangle := box_001011010.half true false

private def pw60 := cornerPower qLo qHi (4516823/16777216:ℚ) (1249541702157,1249541702177) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (20769751/16777216:ℚ) (14026330986820,14026330986855) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (12784681/16777216:ℚ) (6500202349102,6500202349123) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw58,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3218239/16777216:ℚ) (730164730076,730164730092) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (18946879/16777216:ℚ) (12125906345929,12125906345947) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (12510401/16777216:ℚ) (6280563985759,6280563985781) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (5315391/16777216:ℚ) (1617376030246,1617376030269) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw63,pw45,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1523805/8388608:ℚ) (669764887672,669764887687) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (9650269/8388608:ℚ) (12486600184751,12486600184772) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6078371/8388608:ℚ) (6001495336463,6001495336486) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2572381/8388608:ℚ) (1535862010088,1535862010110) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw63,pw58,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-7/8:ℚ) pw72.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw72 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw74.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw74 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010110100 : CornerCheck form profiles criticalQ box_0010110100 :=
  cornerCheck_leaf box_0010110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_0010110101 : RayRectangle := box_001011010.half true true

private def pw75 := cornerPower qLo qHi (2173097/8388608:ℚ) (1175557559161,1175557559180) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (10561705/8388608:ℚ) (14406755933167,14406755933205) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (6215511/8388608:ℚ) (6217519863323,6217519863346) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw75,pw76,pw77,pw75]⟩

private def pw78 := cornerPower qLo qHi (2876981/16777216:ℚ) (611311852646,611311852660) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (19654197/16777216:ℚ) (12851181152631,12851181152655) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (11803083/16777216:ℚ) (5727136021378,5727136021403) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (4974133/16777216:ℚ) (1455914372044,1455914372065) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw63,pw15,![pw78,pw79,pw80,pw81]⟩

private def gap9Cap : ℚ := pw73.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010110101 : CornerCheck form profiles criticalQ box_0010110101 :=
  cornerCheck_leaf box_0010110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_001011010 : CornerCheck form profiles criticalQ box_001011010 :=
  cornerCheck_split box_001011010 true check_0010110100 check_0010110101

private def box_001011011 : RayRectangle := box_00101101.half false true

private def pw82 := cornerPower qLo qHi (175971/2097152:ℚ) (196916041750,196916041758) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2273123/2097152:ℚ) (11362205404293,11362205404306) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1396893/2097152:ℚ) (5251783208322,5251783208348) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (700259/2097152:ℚ) (1757800146031,1757800146055) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw82,pw83,pw84,pw85]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (-7/8:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := pw58.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw58 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001011011 : CornerCheck form profiles criticalQ box_001011011 :=
  cornerCheck_leaf box_001011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt18 pt13 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_00101101 : CornerCheck form profiles criticalQ box_00101101 :=
  cornerCheck_split box_00101101 false check_001011010 check_001011011

private theorem check_0010110 : CornerCheck form profiles criticalQ box_0010110 :=
  cornerCheck_split box_0010110 true check_00101100 check_00101101

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw86 := cornerPower qLo qHi (765329/8388608:ℚ) (224848425544,224848425553) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (7623279/8388608:ℚ) (8593059959442,8593059959454) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (4959633/8388608:ℚ) (4347580072108,4347580072136) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3428975/8388608:ℚ) (2422152721241,2422152721267) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw86,pw87,pw88,pw89]⟩

private def gap12Cap : ℚ := pw45.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010111 : CornerCheck form profiles criticalQ box_0010111 :=
  cornerCheck_leaf box_0010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt19 pt11 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw90 := cornerPower qLo qHi (434755/4194304:ℚ) (275257165865,275257165874) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1662397/4194304:ℚ) (2306554370153,2306554370179) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3580483/4194304:ℚ) (7781872116239,7781872116255) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (2710973/4194304:ℚ) (5007195961912,5007195961938) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (776013/4194304:ℚ) (689531149515,689531149530) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2369715/4194304:ℚ) (4045634983028,4045634983055) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2873165/4194304:ℚ) (5490244828802,5490244828827) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw94,pw95,pw96,pw95]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw97 := cornerPower qLo qHi (473321/2097152:ℚ) (944849717299,944849717317) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1361687/2097152:ℚ) (5043547717572,5043547717598) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1259753/2097152:ℚ) (4458381783730,4458381783757) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1099543/2097152:ℚ) (3593755075527,3593755075555) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw97,pw98,pw99,pw100]⟩

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt11 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw101 := cornerPower qLo qHi (1117271/4194304:ℚ) (1228674539080,1228674539100) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3077033/4194304:ℚ) (6120382431541,6120382431564) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (2165847/4194304:ℚ) (3508042420081,3508042420109) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2028457/4194304:ℚ) (3161940433585,3161940433612) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw101,pw102,pw103,pw104]⟩

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw105 := cornerPower qLo qHi (3021239/8388608:ℚ) (1981807622452,1981807622476) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3270217/8388608:ℚ) (2246832596655,2246832596681) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (5118391/8388608:ℚ) (4570209265391,4570209265418) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (5367369/8388608:ℚ) (4927545964281,4927545964308) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw105,pw106,pw107,pw108]⟩

private def gap13Cap : ℚ := pw30.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt5 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw109 := cornerPower qLo qHi (4573265/16777216:ℚ) (1274379936832,1274379936853) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8009647/16777216:ℚ) (3097834468572,3097834468600) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (10864721/16777216:ℚ) (5022448449117,5022448449143) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (10106799/16777216:ℚ) (4478574678204,4478574678231) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (5255781/16777216:ℚ) (1588722059109,1588722059132) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (9424283/16777216:ℚ) (4008777415569,4008777415597) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (9450085/16777216:ℚ) (4026186802671,4026186802699) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw113,pw114,pw115,pw114]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def box_001111010 : RayRectangle := box_00111101.half true false

private def pw116 := cornerPower qLo qHi (2063913/8388608:ℚ) (1083328560179,1083328560199) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (5800407/8388608:ℚ) (5572360286351,5572360286376) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4685353/8388608:ℚ) (3972716420090,3972716420117) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (4227543/8388608:ℚ) (3375298615739,3375298615767) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw13,pw45,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (5597039/16777216:ℚ) (1755297769934,1755297769958) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10131601/16777216:ℚ) (4496006524269,4496006524296) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8742767/16777216:ℚ) (3559123788290,3559123788318) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (9083025/16777216:ℚ) (3781153563942,3781153563970) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw120,pw121,pw122,pw123]⟩

private theorem check_001111010 : CornerCheck form profiles criticalQ box_001111010 :=
  cornerCheck_leaf box_001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111011 : RayRectangle := box_00111101.half true true

private def pw124 := cornerPower qLo qHi (5938297/16777216:ℚ) (1927924463629,1927924463653) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (10838919/16777216:ℚ) (5003556907115,5003556907141) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (8035449/16777216:ℚ) (3113666112249,3113666112277) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8741767/16777216:ℚ) (3558478581913,3558478581941) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw124,pw125,pw126,pw127]⟩

private theorem check_001111011 : CornerCheck form profiles criticalQ box_001111011 :=
  cornerCheck_leaf box_001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt24 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_split box_00111101 true check_001111010 check_001111011

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw128 := cornerPower qLo qHi (3362497/8388608:ℚ) (2348148271877,2348148271903) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (3977535/8388608:ℚ) (3064445248369,3064445248396) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4411073/8388608:ℚ) (3610477179295,3610477179323) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (5026111/8388608:ℚ) (4440303850200,4440303850227) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw128,pw129,pw130,pw131]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt25 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw132 := cornerPower qLo qHi (11980775/33554432:ℚ) (1954797521419,1954797521444) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (17379353/33554432:ℚ) (3524929205302,3524929205330) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (18272231/33554432:ℚ) (3816242551191,3816242551219) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (19476505/33554432:ℚ) (4222505830489,4222505830516) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw45,pw30,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (12663291/33554432:ℚ) (2134217280513,2134217280538) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (18793989/33554432:ℚ) (3990395355778,3990395355805) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16857595/33554432:ℚ) (3358680427241,3358680427268) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw136,pw137,pw138,pw137]⟩

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt29 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def box_00111111010 : RayRectangle := box_0011111101.half true false

private def pw139 := cornerPower qLo qHi (1441917/4194304:ℚ) (1840864216594,1840864216618) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2621315/4194304:ℚ) (4747277931521,4747277931548) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2097277/4194304:ℚ) (3333648242577,3333648242604) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (2228099/4194304:ℚ) (3669192607947,3669192607975) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (13004549/33554432:ℚ) (2226090938174,2226090938199) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (19501307/33554432:ℚ) (4231031463266,4231031463293) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (16150277/33554432:ℚ) (3138076969720,3138076969748) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (18452731/33554432:ℚ) (3876165318076,3876165318103) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw45,pw58,![pw143,pw144,pw145,pw146]⟩

private theorem check_00111111010 : CornerCheck form profiles criticalQ box_00111111010 :=
  cornerCheck_leaf box_00111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111011 : RayRectangle := box_0011111101.half true true

private def pw147 := cornerPower qLo qHi (13345807/33554432:ℚ) (2319385875852,2319385875878) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (20208625/33554432:ℚ) (4476828444389,4476828444416) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15442959/33554432:ℚ) (2923054625864,2923054625891) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (18111473/33554432:ℚ) (3763164419264,3763164419292) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw147,pw148,pw149,pw150]⟩

private theorem check_00111111011 : CornerCheck form profiles criticalQ box_00111111011 :=
  cornerCheck_leaf box_00111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt30 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_split box_0011111101 true check_00111111010 check_00111111011

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw151 := cornerPower qLo qHi (1766563/4194304:ℚ) (2539789974137,2539789974164) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2165597/4194304:ℚ) (3507400647143,3507400647171) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2028707/4194304:ℚ) (3162558112154,3162558112181) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2427741/4194304:ℚ) (4203767467192,4203767467219) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw151,pw152,pw153,pw154]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt33 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw155 := cornerPower qLo qHi (26795795/67108864:ℚ) (2333750720182,2333750720208) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (36118765/67108864:ℚ) (3746024399917,3746024399944) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (33087251/67108864:ℚ) (3260074935269,3260074935297) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (38215917/67108864:ℚ) (4096568680757,4096568680784) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw58,pw45,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (28160827/67108864:ℚ) (2524968632310,2524968632336) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (38948037/67108864:ℚ) (4221651451677,4221651451705) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (30257979/67108864:ℚ) (2829424565590,2829424565617) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (36850885/67108864:ℚ) (3867083927147,3867083927174) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw58,pw15,![pw159,pw160,pw161,pw162]⟩

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt36 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw163 := cornerPower qLo qHi (27478311/67108864:ℚ) (2428665062510,2428665062536) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (37533401/67108864:ℚ) (3981216023259,3981216023287) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31672615/67108864:ℚ) (3041936352677,3041936352705) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw163,pw164,pw165,pw164]⟩

private def pw166 := cornerPower qLo qHi (7236881/16777216:ℚ) (2637677393413,2637677393439) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (9016047/16777216:ℚ) (3737056838886,3737056838914) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (7761169/16777216:ℚ) (2946904329745,2946904329772) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (9540335/16777216:ℚ) (4087299888927,4087299888954) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw15,pw58,![pw166,pw167,pw168,pw169]⟩

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt40 pt37 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def pw170 := cornerPower qLo qHi (56425835/134217728:ℚ) (2532375301324,2532375301350) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (73597589/134217728:ℚ) (3858423614562,3858423614590) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (62717291/134217728:ℚ) (2994281194781,2994281194809) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (75694741/134217728:ℚ) (4034129258094,4034129258122) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw73,pw58,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (57790867/134217728:ℚ) (2630158410816,2630158410843) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (76426861/134217728:ℚ) (4096146230921,4096146230949) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (59888019/134217728:ℚ) (2783032607578,2783032607604) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (74329709/134217728:ℚ) (3919434537474,3919434537502) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw73,pw15,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw179 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap14Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw179.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw179 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def pw180 := cornerPower qLo qHi (3703755/8388608:ℚ) (2736924325613,2736924325640) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (4684853/8388608:ℚ) (3972044495262,3972044495289) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw180,pw181,pw180,pw181]⟩

private def gap15Cap : ℚ := pw178.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw178 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_leaf box_0011111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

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
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw182 := cornerPower qLo qHi (3912117/8388608:ℚ) (2984947443963,2984947443990) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (8106421/8388608:ℚ) (9472100025072,9472100025078) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8670795/8388608:ℚ) (10538392144016,10538392144023) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw182,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (5277149/8388608:ℚ) (4796915150455,4796915150482) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1082845/8388608:ℚ) (389737709067,389737709078) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (7305763/8388608:ℚ) (8032739858378,8032739858393) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw185,pw186,pw185,pw187]⟩

private def gap16Cap : ℚ := pw13.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw188 := cornerPower qLo qHi (59499/131072:ℚ) (2859943481607,2859943481634) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6037/131072:ℚ) (76102417930,76102417935) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (92267/131072:ℚ) (5732591932776,5732591932800) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (104341/131072:ℚ) (6966291573685,6966291573704) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (1122613/2097152:ℚ) (3713995968413,3713995968440) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (450251/2097152:ℚ) (872905696782,872905696799) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (1498827/2097152:ℚ) (5872029175071,5872029175095) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw192,pw193,pw192,pw194]⟩

private def gap17Cap : ℚ := pw30.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt25 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw195 := cornerPower qLo qHi (7511691/16777216:ℚ) (2798184387234,2798184387261) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (5071221/16777216:ℚ) (1501211287854,1501211287876) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (9608843/16777216:ℚ) (4133916794058,4133916794085) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (11362677/16777216:ℚ) (5392152416825,5392152416850) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (8194207/16777216:ℚ) (3211730681375,3211730681403) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6485857/16777216:ℚ) (2217189039035,2217189039061) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (10680161/16777216:ℚ) (4887897976951,4887897976978) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw199,pw200,pw199,pw201]⟩

private def gap18Cap : ℚ := pw45.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt31 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw202 := cornerPower qLo qHi (14919201/33554432:ℚ) (2767491797349,2767491797376) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (14440927/33554432:ℚ) (2628199585267,2628199585293) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (17016353/33554432:ℚ) (3408951798964,3408951798992) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (20732383/33554432:ℚ) (4662118216919,4662118216946) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw45,pw30,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (15601717/33554432:ℚ) (2970825485000,2970825485027) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (15855563/33554432:ℚ) (3047800763460,3047800763488) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (20049867/33554432:ℚ) (4421213926988,4421213927016) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw206,pw207,pw206,pw208]⟩

private def gap19Cap : ℚ := pw58.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw58 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt37 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw209 := cornerPower qLo qHi (29734221/67108864:ℚ) (2752192399021,2752192399048) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (33180339/67108864:ℚ) (3274624053389,3274624053417) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (31831373/67108864:ℚ) (3066138650694,3066138650721) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (39471795/67108864:ℚ) (4311984801628,4311984801655) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw58,pw45,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (30416737/67108864:ℚ) (2852990153907,2852990153934) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (34594975/67108864:ℚ) (3498648467169,3498648467197) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (38789279/67108864:ℚ) (4194409824520,4194409824548) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw213,pw214,pw213,pw215]⟩

private def gap20Cap : ℚ := pw73.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_leaf box_010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt41 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def pw216 := cornerPower qLo qHi (59364261/134217728:ℚ) (2744554443853,2744554443880) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (70659163/134217728:ℚ) (3617127678748,3617127678775) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (61461413/134217728:ℚ) (2899806922285,2899806922312) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (76950619/134217728:ℚ) (4140727034691,4140727034719) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw73,pw58,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (60729293/134217728:ℚ) (2845250036878,2845250036905) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (73488435/134217728:ℚ) (3849357598243,3849357598271) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (58632141/134217728:ℚ) (2691100963456,2691100963483) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (75585587/134217728:ℚ) (4024912896557,4024912896584) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw73,pw15,![pw220,pw221,pw222,pw223]⟩

private def gap21Cap : ℚ := pw178.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw178 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101010 : CornerCheck form profiles criticalQ box_0101010101010 :=
  cornerCheck_leaf box_0101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt44 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def pw224 := cornerPower qLo qHi (31099253/67108864:ℚ) (2955119768322,2955119768349) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (36009611/67108864:ℚ) (3728097212798,3728097212826) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (29002101/67108864:ℚ) (2645563783655,2645563783682) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (38106763/67108864:ℚ) (4078038848060,4078038848087) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw58,pw15,![pw224,pw225,pw226,pw227]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw179.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw179 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101011 : CornerCheck form profiles criticalQ box_0101010101011 :=
  cornerCheck_leaf box_0101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw228 := cornerPower qLo qHi (15942975/33554432:ℚ) (3074475131456,3074475131484) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (16562881/33554432:ℚ) (3266091082835,3266091082862) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (14894399/33554432:ℚ) (2760203346889,2760203346916) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (19708609/33554432:ℚ) (4302538902701,4302538902729) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw45,pw58,![pw228,pw229,pw230,pw231]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw74.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw74 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010110 : CornerCheck form profiles criticalQ box_010101010110 :=
  cornerCheck_leaf box_010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt54 pt52 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def pw232 := cornerPower qLo qHi (16284233/33554432:ℚ) (3179430812547,3179430812574) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (17270199/33554432:ℚ) (3489904360300,3489904360328) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (14187081/33554432:ℚ) (2555353118235,2555353118261) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (19367351/33554432:ℚ) (4185059880486,4185059880513) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw232,pw233,pw234,pw235]⟩

private theorem check_010101010111 : CornerCheck form profiles criticalQ box_010101010111 :=
  cornerCheck_leaf box_010101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw236 := cornerPower qLo qHi (8535465/16777216:ℚ) (3426297428165,3426297428192) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (7193175/16777216:ℚ) (2612473836169,2612473836196) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (7486889/16777216:ℚ) (2783555054701,2783555054728) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (10338903/16777216:ℚ) (4642681268734,4642681268760) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw236,pw237,pw238,pw239]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw59.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt50 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw240 := cornerPower qLo qHi (8876723/16777216:ℚ) (3645942463554,3645942463582) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (7900493/16777216:ℚ) (3031189758889,3031189758916) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (6779571/16777216:ℚ) (2378423732168,2378423732194) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (9997645/16777216:ℚ) (4402154376591,4402154376618) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw240,pw241,pw242,pw243]⟩

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_leaf box_0101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw244 := cornerPower qLo qHi (2415855/4194304:ℚ) (4171193677491,4171193677519) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1254161/4194304:ℚ) (1475685056852,1475685056874) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (1891567/4194304:ℚ) (2830475890437,2830475890464) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2827025/4194304:ℚ) (5351160408221,5351160408247) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw244,pw245,pw246,pw247]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt50 pt48 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def pw248 := cornerPower qLo qHi (5002339/8388608:ℚ) (4407063641913,4407063641941) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2861981/8388608:ℚ) (1818803636750,1818803636774) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (3429475/8388608:ℚ) (2422712536486,2422712536512) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (5483421/8388608:ℚ) (5097476162118,5097476162144) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw45,![pw248,pw249,pw250,pw251]⟩

private theorem check_010101110 : CornerCheck form profiles criticalQ box_010101110 :=
  cornerCheck_leaf box_010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_010101111 : RayRectangle := box_01010111.half true true

private def pw252 := cornerPower qLo qHi (646621/1048576:ℚ) (4647687840059,4647687840086) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (401955/1048576:ℚ) (2187691039330,2187691039356) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (384477/1048576:ℚ) (2038848730625,2038848730649) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (664099/1048576:ℚ) (4848368330129,4848368330155) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw252,pw253,pw254,pw255]⟩

private theorem check_010101111 : CornerCheck form profiles criticalQ box_010101111 :=
  cornerCheck_leaf box_010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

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

private def pw256 := cornerPower qLo qHi (5959665/8388608:ℚ) (5816794284732,5816794284757) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (331791/8388608:ℚ) (59782559697,59782559702) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (3862513/8388608:ℚ) (2925182832038,2925182832065) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (6623247/8388608:ℚ) (6876268307685,6876268307705) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw256,pw257,pw258,pw259]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt46 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw260 := cornerPower qLo qHi (6300923/8388608:ℚ) (6353481678967,6353481678989) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1039109/8388608:ℚ) (365084482881,365084482892) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (3155195/8388608:ℚ) (2122872776053,2122872776078) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (6281989/8388608:ℚ) (6323248281859,6323248281882) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw260,pw261,pw262,pw263]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt62 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half true true

private def box_01011110 : RayRectangle := box_0101111.half false false

private def box_010111100 : RayRectangle := box_01011110.half true false

private def pw264 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (11132633/16777216:ℚ) (5220153859785,5220153859811) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (3547431/16777216:ℚ) (852035895010,852035895027) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (6938329/16777216:ℚ) (2467302189217,2467302189243) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (11936039/16777216:ℚ) (5829723712570,5829723712594) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw264,pw30,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (11473891/16777216:ℚ) (5476040401210,5476040401235) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (4254749/16777216:ℚ) (1136597015616,1136597015636) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (6231011/16777216:ℚ) (2080704213447,2080704213472) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (11594781/16777216:ℚ) (5567767915269,5567767915294) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw264,pw45,![pw269,pw270,pw271,pw272]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010111100 : CornerCheck form profiles criticalQ box_010111100 :=
  cornerCheck_leaf box_010111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_010111101 : RayRectangle := box_01011110.half true true

private def pw273 := cornerPower qLo qHi (11815149/16777216:ℚ) (5736418290674,5736418290699) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (4962067/16777216:ℚ) (1450320759076,1450320759098) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (5523693/16777216:ℚ) (1718980174351,1718980174375) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (11253523/16777216:ℚ) (5310283967065,5310283967091) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw264,pw15,![pw273,pw274,pw275,pw276]⟩

private theorem check_010111101 : CornerCheck form profiles criticalQ box_010111101 :=
  cornerCheck_leaf box_010111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_01011110 : CornerCheck form profiles criticalQ box_01011110 :=
  cornerCheck_split box_01011110 true check_010111100 check_010111101

private def box_01011111 : RayRectangle := box_0101111.half false true

private def pw277 := cornerPower qLo qHi (6642181/8388608:ℚ) (6907450457590,6907450457610) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1746427/8388608:ℚ) (831353075902,831353075919) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (2447877/8388608:ℚ) (1419721206177,1419721206199) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (5940731/8388608:ℚ) (5787531254193,5787531254217) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw281.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw281 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011111 : CornerCheck form profiles criticalQ box_01011111 :=
  cornerCheck_leaf box_01011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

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

private def pw282 := cornerPower qLo qHi (6850543/8388608:ℚ) (7254022969744,7254022969762) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (9926673/8388608:ℚ) (13058180151577,13058180151603) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw282,pw282,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (8215575/8388608:ℚ) (9675045620747,9675045620752) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (4021271/8388608:ℚ) (3118023467201,3118023467228) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8561641/8388608:ℚ) (10328899262336,10328899262341) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw284,pw285,pw285,pw286]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt46 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw287 := cornerPower qLo qHi (8898091/8388608:ℚ) (10979587999720,10979587999729) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (2606635/8388608:ℚ) (1568403112523,1568403112546) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (7879125/8388608:ℚ) (9054618220589,9054618220598) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw287,pw288,pw288,pw289]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt65 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def box_0111100 : RayRectangle := box_011110.half true false

private def pw290 := cornerPower qLo qHi (3714439/4194304:ℚ) (8248344671103,8248344671117) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (568711/4194304:ℚ) (421327516074,421327516086) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1617287/4194304:ℚ) (2208142606997,2208142607022) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (3625593/4194304:ℚ) (7937837755152,7937837755167) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (971267/1048576:ℚ) (8856907693536,8856907693546) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (53763/1048576:ℚ) (90201519746,90201519752) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (315907/1048576:ℚ) (1493379159110,1493379159132) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (863741/1048576:ℚ) (7353941973207,7353941973225) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw35,pw30,![pw294,pw295,pw296,pw297]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111100 : CornerCheck form profiles criticalQ box_0111100 :=
  cornerCheck_leaf box_0111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt66 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0111101 : RayRectangle := box_011110.half true true

private def pw298 := cornerPower qLo qHi (4055697/4194304:ℚ) (9481311570157,9481311570163) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (138607/4194304:ℚ) (44964427427,44964427432) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (909969/4194304:ℚ) (887495365566,887495365584) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (3284335/4194304:ℚ) (6786677932819,6786677932840) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw298,pw299,pw300,pw301]⟩

private theorem check_0111101 : CornerCheck form profiles criticalQ box_0111101 :=
  cornerCheck_leaf box_0111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt70 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_split box_011110 true check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half false true

private def box_0111110 : RayRectangle := box_011111.half true false

private def pw302 := cornerPower qLo qHi (9239349/8388608:ℚ) (11654442666873,11654442666888) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (1899317/8388608:ℚ) (949626150244,949626150262) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (7537867/8388608:ℚ) (8440964526712,8440964526724) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw302,pw303,pw303,pw304]⟩

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111110 : CornerCheck form profiles criticalQ box_0111110 :=
  cornerCheck_leaf box_0111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0111111 : RayRectangle := box_011111.half true true

private def box_01111110 : RayRectangle := box_0111111.half true false

private def pw305 := cornerPower qLo qHi (7940765/8388608:ℚ) (9167147437332,9167147437341) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (76445/8388608:ℚ) (5836282683,5836282686) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (2173597/8388608:ℚ) (1175986288304,1175986288324) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (6739299/8388608:ℚ) (7068209483885,7068209483904) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw35,pw45,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (4704989/4194304:ℚ) (11997412209817,11997412209835) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (772829/4194304:ℚ) (685052416687,685052416702) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3683619/4194304:ℚ) (8140134335444,8140134335458) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw309,pw310,pw310,pw311]⟩

private theorem check_01111110 : CornerCheck form profiles criticalQ box_01111110 :=
  cornerCheck_leaf box_01111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt78 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_01111111 : RayRectangle := box_0111111.half true true

private def pw312 := cornerPower qLo qHi (9580607/8388608:ℚ) (12344039132566,12344039132587) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1191999/8388608:ℚ) (453816803839,453816803851) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (7196609/8388608:ℚ) (7843352570907,7843352570923) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw312,pw313,pw313,pw314]⟩

private theorem check_01111111 : CornerCheck form profiles criticalQ box_01111111 :=
  cornerCheck_leaf box_01111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt76 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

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

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def box_1000000 : RayRectangle := box_100000.half false false

private def box_10000000 : RayRectangle := box_1000000.half true false

private def box_100000000 : RayRectangle := box_10000000.half false false

private def box_1000000000 : RayRectangle := box_100000000.half true false

private def pw315 := cornerPower qLo qHi (4175565/16777216:ℚ) (1103253423447,1103253423466) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (21477069/16777216:ℚ) (14790925092514,14790925092556) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (12077363/16777216:ℚ) (5939503296223,5939503296247) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw58,![pw315,pw316,pw317,pw315]⟩

private def pw318 := cornerPower qLo qHi (169147/1048576:ℚ) (554852777278,554852777292) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (1250491/1048576:ℚ) (13219620063144,13219620063172) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (715589/1048576:ℚ) (5457544111974,5457544111999) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (300219/1048576:ℚ) (1377555203108,1377555203130) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw63,pw58,![pw318,pw319,pw320,pw321]⟩

private theorem check_1000000000 : CornerCheck form profiles criticalQ box_1000000000 :=
  cornerCheck_leaf box_1000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt81 pt18 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1000000001 : RayRectangle := box_100000000.half true true

private def pw322 := cornerPower qLo qHi (500617/2097152:ℚ) (1032657465255,1032657465274) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2728841/2097152:ℚ) (15178812749616,15178812749661) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (1465463/2097152:ℚ) (5666208887673,5666208887698) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw322,pw323,pw324,pw322]⟩

private def pw325 := cornerPower qLo qHi (2535723/16777216:ℚ) (500438952285,500438952298) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (20361515/16777216:ℚ) (13591888463800,13591888463832) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (11095765/16777216:ℚ) (5192780196427,5192780196453) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (4632875/16777216:ℚ) (1300807689748,1300807689769) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw63,pw45,![pw325,pw326,pw327,pw328]⟩

private theorem check_1000000001 : CornerCheck form profiles criticalQ box_1000000001 :=
  cornerCheck_leaf box_1000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_100000000 : CornerCheck form profiles criticalQ box_100000000 :=
  cornerCheck_split box_100000000 true check_1000000000 check_1000000001

private def box_100000001 : RayRectangle := box_10000000.half false true

private def pw329 := cornerPower qLo qHi (533255/8388608:ℚ) (126820149107,126820149114) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (9446151/8388608:ℚ) (12070591846614,12070591846632) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (5233913/8388608:ℚ) (4734773320564,4734773320591) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (2630407/8388608:ℚ) (1591134064048,1591134064070) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw35,pw45,![pw329,pw330,pw331,pw332]⟩

private theorem check_100000001 : CornerCheck form profiles criticalQ box_100000001 :=
  cornerCheck_leaf box_100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt84 pt19 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10000000 : CornerCheck form profiles criticalQ box_10000000 :=
  cornerCheck_split box_10000000 false check_100000000 check_100000001

private def box_10000001 : RayRectangle := box_1000000.half true true

private def pw333 := cornerPower qLo qHi (1831839/8388608:ℚ) (896711335282,896711335299) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (11269023/8388608:ℚ) (15965643635069,15965643635123) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (5508193/8388608:ℚ) (5134023586852,5134023586878) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw333,pw334,pw335,pw333]⟩

private def pw336 := cornerPower qLo qHi (181313/4194304:ℚ) (68824820083,68824820088) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (4899905/4194304:ℚ) (12794666197464,12794666197488) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (2440127/4194304:ℚ) (4237810913164,4237810913192) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (1229889/4194304:ℚ) (1430676716879,1430676716901) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw35,pw30,![pw336,pw337,pw338,pw339]⟩

private theorem check_10000001 : CornerCheck form profiles criticalQ box_10000001 :=
  cornerCheck_leaf box_10000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt86 pt85 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1000000 : CornerCheck form profiles criticalQ box_1000000 :=
  cornerCheck_split box_1000000 true check_10000000 check_10000001

private def box_1000001 : RayRectangle := box_100000.half false true

private def pw340 := cornerPower qLo qHi (1106587/8388608:ℚ) (403368160984,403368160996) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (8330597/8388608:ℚ) (9890614617876,9890614617880) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (4252315/8388608:ℚ) (3406699892374,3406699892402) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3087717/8388608:ℚ) (2051366243285,2051366243310) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw340,pw341,pw342,pw343]⟩

private theorem check_1000001 : CornerCheck form profiles criticalQ box_1000001 :=
  cornerCheck_leaf box_1000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt87 pt20 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_split box_100000 false check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half true true

private def box_1000010 : RayRectangle := box_100001.half false false

private def pw344 := cornerPower qLo qHi (1490581/8388608:ℚ) (646767578312,646767578327) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (11976341/8388608:ℚ) (17582858943886,17582858943955) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (4800875/8388608:ℚ) (4129081244927,4129081244955) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw344,pw345,pw346,pw344]⟩

private def pw347 := cornerPower qLo qHi (2671/1048576:ℚ) (773970699,773970702) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (1313391/1048576:ℚ) (14288940152419,14288940152457) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (521617/1048576:ℚ) (3306458013284,3306458013311) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (264815/1048576:ℚ) (1129108145869,1129108145889) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw347,pw348,pw349,pw350]⟩

private theorem check_1000010 : CornerCheck form profiles criticalQ box_1000010 :=
  cornerCheck_leaf box_1000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt89 pt87 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1000011 : RayRectangle := box_100001.half false true

private def pw351 := cornerPower qLo qHi (1447845/8388608:ℚ) (617624621602,617624621617) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (9037915/8388608:ℚ) (11254299649240,11254299649252) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (3544997/8388608:ℚ) (2553328499226,2553328499252) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (2746459/8388608:ℚ) (1703825396991,1703825397015) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw351,pw352,pw353,pw354]⟩

private theorem check_1000011 : CornerCheck form profiles criticalQ box_1000011 :=
  cornerCheck_leaf box_1000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt90 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_split box_100001 false check_1000010 check_1000011

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw355 := cornerPower qLo qHi (808065/8388608:ℚ) (245071041421,245071041430) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13390977/8388608:ℚ) (20986563501229,20986563501336) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3386239/8388608:ℚ) (2374480947739,2374480947765) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw355,pw356,pw357,pw355]⟩

private def pw358 := cornerPower qLo qHi (2130361/8388608:ℚ) (1139127026107,1139127026126) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (10452551/8388608:ℚ) (14171481808158,14171481808195) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (2063943/8388608:ℚ) (1083353518244,1083353518263) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw358,pw359,pw358,pw360]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt92 pt91 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw361 := cornerPower qLo qHi (321975/1048576:ℚ) (1539098719883,1539098719906) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (857673/1048576:ℚ) (7272225978978,7272225978997) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (453047/1048576:ℚ) (2644538352143,2644538352170) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (464457/1048576:ℚ) (2750876142457,2750876142484) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw361,pw362,pw363,pw364]⟩

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt88 pt24 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw365 := cornerPower qLo qHi (1458529/4194304:ℚ) (1874591474658,1874591474682) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3784351/4194304:ℚ) (8495757586790,8495757586802) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1687199/4194304:ℚ) (2361334335971,2361334335997) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw365,pw366,pw365,pw367]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def pw368 := cornerPower qLo qHi (1799787/4194304:ℚ) (2615912963702,2615912963728) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4491669/4194304:ℚ) (11146774389298,11146774389309) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (751211/4194304:ℚ) (654929770465,654929770480) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (1345941/4194304:ℚ) (1650474459741,1650474459764) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw368,pw369,pw370,pw371]⟩

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_leaf box_100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt93 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def box_100110000 : RayRectangle := box_10011000.half true false

private def box_1001100000 : RayRectangle := box_100110000.half true false

private def pw372 := cornerPower qLo qHi (4639713/16777216:ℚ) (1303852063752,1303852063773) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (12661791/16777216:ℚ) (6401449830374,6401449830396) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (8309729/16777216:ℚ) (3283791552603,3283791552630) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (7943199/16777216:ℚ) (3057200479645,3057200479673) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (3054463/8388608:ℚ) (2016460541042,2016460541067) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (5596289/8388608:ℚ) (5264774961831,5264774961857) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (3840895/8388608:ℚ) (2899276525560,2899276525587) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (4285569/8388608:ℚ) (3449021531082,3449021531109) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw376,pw377,pw378,pw379]⟩

private theorem check_1001100000 : CornerCheck form profiles criticalQ box_1001100000 :=
  cornerCheck_leaf box_1001100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt97 pt30 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1001100001 : RayRectangle := box_100110000.half true true

private def pw380 := cornerPower qLo qHi (2405171/8388608:ℚ) (1380664625290,1380664625312) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (6507725/8388608:ℚ) (6687147656798,6687147656819) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (3978035/8388608:ℚ) (3065055828713,3065055828740) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (3886285/8388608:ℚ) (2953768488983,2953768489011) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw13,pw45,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (6279555/16777216:ℚ) (2106455195229,2106455195254) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (11546237/16777216:ℚ) (5530866698972,5530866698997) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (7328131/16777216:ℚ) (2690584989450,2690584989477) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (8400509/16777216:ℚ) (3340831782085,3340831782113) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw384,pw385,pw386,pw387]⟩

private theorem check_1001100001 : CornerCheck form profiles criticalQ box_1001100001 :=
  cornerCheck_leaf box_1001100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt99 pt98 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_100110000 : CornerCheck form profiles criticalQ box_100110000 :=
  cornerCheck_split box_100110000 true check_1001100000 check_1001100001

private def box_100110001 : RayRectangle := box_10011000.half true true

private def box_1001100010 : RayRectangle := box_100110001.half false false

private def pw388 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (11089897/33554432:ℚ) (1729476079792,1729476079816) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (24561687/33554432:ℚ) (6098889123249,6098889123273) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (15284201/33554432:ℚ) (2875570182148,2875570182175) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (16173079/33554432:ℚ) (3145102107014,3145102107042) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw388,pw45,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (11772413/33554432:ℚ) (1901188946747,1901188946771) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (25976323/33554432:ℚ) (6664939429093,6664939429114) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (13869565/33554432:ℚ) (2465303609508,2465303609535) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (15490563/33554432:ℚ) (2937348832808,2937348832835) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw388,pw30,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap32Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-3/16:ℚ) pw397.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw397 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001100010 : CornerCheck form profiles criticalQ box_1001100010 :=
  cornerCheck_leaf box_1001100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt94 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1001100011 : RayRectangle := box_100110001.half false true

private def pw398 := cornerPower qLo qHi (6620813/16777216:ℚ) (2290754521276,2290754521302) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (12253555/16777216:ℚ) (6077423734018,6077423734042) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (8059251/16777216:ℚ) (3128296986394,3128296986421) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw398,pw399,pw398,pw400]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (-3/16:ℚ) (-1/8:ℚ) pw46.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001100011 : CornerCheck form profiles criticalQ box_1001100011 :=
  cornerCheck_leaf box_1001100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt100 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_100110001 : CornerCheck form profiles criticalQ box_100110001 :=
  cornerCheck_split box_100110001 false check_1001100010 check_1001100011

private theorem check_10011000 : CornerCheck form profiles criticalQ box_10011000 :=
  cornerCheck_split box_10011000 true check_100110000 check_100110001

private def box_10011001 : RayRectangle := box_1001100.half true true

private def pw401 := cornerPower qLo qHi (7303329/16777216:ℚ) (2676166197932,2676166197959) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (13668191/16777216:ℚ) (7226438309596,7226438309615) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (5206177/16777216:ℚ) (1565022280926,1565022280948) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (7376735/16777216:ℚ) (2718924046239,2718924046266) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw401,pw402,pw403,pw404]⟩

private theorem check_10011001 : CornerCheck form profiles criticalQ box_10011001 :=
  cornerCheck_leaf box_10011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1001100 : CornerCheck form profiles criticalQ box_1001100 :=
  cornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def box_100110100 : RayRectangle := box_10011010.half true false

private def box_1001101000 : RayRectangle := box_100110100.half false false

private def box_10011010000 : RayRectangle := box_1001101000.half true false

private def box_100110100000 : RayRectangle := box_10011010000.half true false

private def pw405 := cornerPower qLo qHi (12047223/33554432:ℚ) (1972009118101,1972009118125) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (22031497/33554432:ℚ) (5133552706526,5133552706552) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (15717239/33554432:ℚ) (3005765814319,3005765814347) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (17312905/33554432:ℚ) (3503592295934,3503592295962) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw30,pw73,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (3379109/8388608:ℚ) (2366561553091,2366561553117) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (5140571/8388608:ℚ) (4601638436229,4601638436256) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (3772325/8388608:ℚ) (2817668842824,2817668842851) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (4485211/8388608:ℚ) (3707127874618,3707127874646) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw45,pw73,![pw409,pw410,pw411,pw412]⟩

private theorem check_100110100000 : CornerCheck form profiles criticalQ box_100110100000 :=
  cornerCheck_leaf box_100110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt105 pt36 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_100110100001 : RayRectangle := box_10011010000.half true true

private def pw413 := cornerPower qLo qHi (13687065/33554432:ℚ) (2414086893198,2414086893224) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (20915943/33554432:ℚ) (4727710524447,4727710524474) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (14735641/33554432:ℚ) (2713718152262,2713718152289) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (17770215/33554432:ℚ) (3651402219761,3651402219789) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw45,pw58,![pw413,pw414,pw415,pw416]⟩

private theorem check_100110100001 : CornerCheck form profiles criticalQ box_100110100001 :=
  cornerCheck_leaf box_100110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt98 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_10011010000 : CornerCheck form profiles criticalQ box_10011010000 :=
  cornerCheck_split box_10011010000 true check_100110100000 check_100110100001

private def box_10011010001 : RayRectangle := box_1001101000.half true true

private def box_100110100010 : RayRectangle := box_10011010001.half false false

private def pw417 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (25904917/67108864:ℚ) (2211974805068,2211974805093) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (43301099/67108864:ℚ) (4993577572706,4993577572733) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (30099221/67108864:ℚ) (2805931193888,2805931193915) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (34912491/67108864:ℚ) (3549679538871,3549679538898) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw417,pw58,![pw418,pw419,pw420,pw421]⟩

private def pw422 := cornerPower qLo qHi (26587433/67108864:ℚ) (2305053791811,2305053791837) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (44715735/67108864:ℚ) (5254606308489,5254606308514) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (28684585/67108864:ℚ) (2599804588447,2599804588473) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (34229975/67108864:ℚ) (3440323443419,3440323443446) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw417,pw45,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap34Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-3/32:ℚ) pw426.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw426 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110100010 : CornerCheck form profiles criticalQ box_100110100010 :=
  cornerCheck_leaf box_100110100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt100 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_100110100011 : RayRectangle := box_10011010001.half false true

private def pw427 := cornerPower qLo qHi (14028323/33554432:ℚ) (2510179330263,2510179330289) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (21623261/33554432:ℚ) (4983605593258,4983605593285) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (17428957/33554432:ℚ) (3540888538380,3540888538407) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw427,pw428,pw427,pw429]⟩

private def gap35Cap : ℚ := cornerSeparatedError qHi (-3/32:ℚ) (-1/16:ℚ) pw59.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110100011 : CornerCheck form profiles criticalQ box_100110100011 :=
  cornerCheck_leaf box_100110100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt107 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_10011010001 : CornerCheck form profiles criticalQ box_10011010001 :=
  cornerCheck_split box_10011010001 false check_100110100010 check_100110100011

private theorem check_1001101000 : CornerCheck form profiles criticalQ box_1001101000 :=
  cornerCheck_split box_1001101000 true check_10011010000 check_10011010001

private def box_1001101001 : RayRectangle := box_100110100.half false true

private def box_10011010010 : RayRectangle := box_1001101001.half true false

private def box_100110100100 : RayRectangle := box_10011010010.half false false

private def box_1001101001000 : RayRectangle := box_100110100100.half true false

private def pw430 := cornerPower qLo qHi (28502085/67108864:ℚ) (2573636959713,2573636959740) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (39655355/67108864:ℚ) (4343810453947,4343810453975) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (29550661/67108864:ℚ) (2725312122813,2725312122840) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (36509627/67108864:ℚ) (3810478496547,3810478496575) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw58,pw73,![pw430,pw431,pw432,pw433]⟩

private theorem check_1001101001000 : CornerCheck form profiles criticalQ box_1001101001000 :=
  cornerCheck_leaf box_1001101001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt106 pt39 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1001101001001 : RayRectangle := box_100110100100.half true true

private def pw434 := cornerPower qLo qHi (28843343/67108864:ℚ) (2622647353007,2622647353033) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (40362673/67108864:ℚ) (4467250754910,4467250754937) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (36168369/67108864:ℚ) (3754181725186,3754181725214) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw434,pw435,pw434,pw436]⟩

private theorem check_1001101001001 : CornerCheck form profiles criticalQ box_1001101001001 :=
  cornerCheck_leaf box_1001101001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_100110100100 : CornerCheck form profiles criticalQ box_100110100100 :=
  cornerCheck_split box_100110100100 true check_1001101001000 check_1001101001001

private def box_100110100101 : RayRectangle := box_10011010010.half false true

private def box_1001101001010 : RayRectangle := box_100110100101.half true false

private def pw437 := cornerPower qLo qHi (14985649/33554432:ℚ) (2787053502525,2787053502552) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (19093071/33554432:ℚ) (4091511042912,4091511042940) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (14461361/33554432:ℚ) (2634096370578,2634096370604) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (18568783/33554432:ℚ) (3914874206673,3914874206701) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw15,pw73,![pw437,pw438,pw439,pw440]⟩

private theorem check_1001101001010 : CornerCheck form profiles criticalQ box_1001101001010 :=
  cornerCheck_leaf box_1001101001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt111 pt44 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1001101001011 : RayRectangle := box_100110100101.half true true

private def pw441 := cornerPower qLo qHi (7578139/16777216:ℚ) (2837517683179,2837517683207) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (9723365/16777216:ℚ) (4212279125686,4212279125714) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (7053851/16777216:ℚ) (2532729053174,2532729053200) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (9199077/16777216:ℚ) (3858010400410,3858010400438) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw15,pw58,![pw441,pw442,pw443,pw444]⟩

private theorem check_1001101001011 : CornerCheck form profiles criticalQ box_1001101001011 :=
  cornerCheck_leaf box_1001101001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_100110100101 : CornerCheck form profiles criticalQ box_100110100101 :=
  cornerCheck_split box_100110100101 true check_1001101001010 check_1001101001011

private theorem check_10011010010 : CornerCheck form profiles criticalQ box_10011010010 :=
  cornerCheck_split box_10011010010 false check_100110100100 check_100110100101

private def box_10011010011 : RayRectangle := box_1001101001.half true true

private def box_100110100110 : RayRectangle := box_10011010011.half false false

private def pw445 := cornerPower qLo qHi (29525859/67108864:ℚ) (2721687622792,2721687622819) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (41777309/67108864:ℚ) (4717938010529,4717938010556) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (27428707/67108864:ℚ) (2421719876838,2421719876864) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (35485853/67108864:ℚ) (3642518998029,3642518998057) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw58,pw45,![pw445,pw446,pw447,pw448]⟩

private theorem check_100110100110 : CornerCheck form profiles criticalQ box_100110100110 :=
  cornerCheck_leaf box_100110100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt110 pt112 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_100110100111 : RayRectangle := box_10011010011.half false true

private def box_1001101001110 : RayRectangle := box_100110100111.half false false

private def pw449 := cornerPower qLo qHi (59155899/134217728:ℚ) (2729302050017,2729302050043) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (79256133/134217728:ℚ) (4339073706251,4339073706278) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (57058747/134217728:ℚ) (2577543487257,2577543487283) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (72964677/134217728:ℚ) (3805965387645,3805965387673) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw73,pw58,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (60520931/134217728:ℚ) (2829793098347,2829793098374) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (82085405/134217728:ℚ) (4587128080857,4587128080884) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (54229475/134217728:ℚ) (2377930752091,2377930752117) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (71599645/134217728:ℚ) (3693731273849,3693731273877) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw73,pw45,![pw453,pw454,pw455,pw456]⟩

private theorem check_1001101001110 : CornerCheck form profiles criticalQ box_1001101001110 :=
  cornerCheck_leaf box_1001101001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1001101001111 : RayRectangle := box_100110100111.half false true

private def pw457 := cornerPower qLo qHi (242149/524288:ℚ) (2939444798412,2939444798439) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (314907/524288:ℚ) (4457680638063,4457680638090) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (209381/524288:ℚ) (2334437233303,2334437233329) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (282139/524288:ℚ) (3745206956556,3745206956584) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw457,pw458,pw459,pw460]⟩

private theorem check_1001101001111 : CornerCheck form profiles criticalQ box_1001101001111 :=
  cornerCheck_leaf box_1001101001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt114 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_100110100111 : CornerCheck form profiles criticalQ box_100110100111 :=
  cornerCheck_split box_100110100111 false check_1001101001110 check_1001101001111

private theorem check_10011010011 : CornerCheck form profiles criticalQ box_10011010011 :=
  cornerCheck_split box_10011010011 false check_100110100110 check_100110100111

private theorem check_1001101001 : CornerCheck form profiles criticalQ box_1001101001 :=
  cornerCheck_split box_1001101001 true check_10011010010 check_10011010011

private theorem check_100110100 : CornerCheck form profiles criticalQ box_100110100 :=
  cornerCheck_split box_100110100 false check_1001101000 check_1001101001

private def box_100110101 : RayRectangle := box_10011010.half true true

private def box_1001101010 : RayRectangle := box_100110101.half false false

private def box_10011010100 : RayRectangle := box_1001101010.half true false

private def box_100110101000 : RayRectangle := box_10011010100.half false false

private def pw461 := cornerPower qLo qHi (806273/2097152:ℚ) (2197891841557,2197891841582) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (1487487/2097152:ℚ) (5801769583361,5801769583385) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (871809/2097152:ℚ) (2487704123806,2487704123832) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1028735/2097152:ℚ) (3233919956671,3233919956698) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw30,pw417,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower qLo qHi (27269949/67108864:ℚ) (2399541142661,2399541142687) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (46130371/67108864:ℚ) (5520511195242,5520511195267) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (33547459/67108864:ℚ) (3332235488119,3332235488147) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw417,pw417,![pw465,pw466,pw465,pw467]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw59.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110101000 : CornerCheck form profiles criticalQ box_100110101000 :=
  cornerCheck_leaf box_100110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt119 pt109 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_100110101001 : RayRectangle := box_10011010100.half false true

private def pw468 := cornerPower qLo qHi (14369581/33554432:ℚ) (2607649035513,2607649035540) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (22330579/33554432:ℚ) (5244444912626,5244444912651) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (13321005/33554432:ℚ) (2312557810378,2312557810404) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (17087699/33554432:ℚ) (3431633464479,3431633464507) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw45,pw417,![pw468,pw469,pw470,pw471]⟩

private theorem check_100110101001 : CornerCheck form profiles criticalQ box_100110101001 :=
  cornerCheck_leaf box_100110101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt120 pt110 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_10011010100 : CornerCheck form profiles criticalQ box_10011010100 :=
  cornerCheck_split box_10011010100 false check_100110101000 check_100110101001

private def box_10011010101 : RayRectangle := box_1001101010.half true true

private def box_100110101010 : RayRectangle := box_10011010101.half false false

private def pw472 := cornerPower qLo qHi (27952465/67108864:ℚ) (2495422117320,2495422117346) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (47545007/67108864:ℚ) (5791229591379,5791229591403) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (25855313/67108864:ℚ) (2205265302882,2205265302908) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (32864943/67108864:ℚ) (3225426318940,3225426318967) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw417,pw30,![pw472,pw473,pw474,pw475]⟩

private def gap37Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw426.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw426 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110101010 : CornerCheck form profiles criticalQ box_100110101010 :=
  cornerCheck_leaf box_100110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt103 pt120 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_100110101011 : RayRectangle := box_10011010101.half false true

private def pw476 := cornerPower qLo qHi (14710839/33554432:ℚ) (2706482336451,2706482336478) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (23037897/33554432:ℚ) (5510162855779,5510162855805) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (12613687/33554432:ℚ) (2120982107838,2120982107863) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (16746441/33554432:ℚ) (3323647370943,3323647370970) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw45,pw30,![pw476,pw477,pw478,pw479]⟩

private theorem check_100110101011 : CornerCheck form profiles criticalQ box_100110101011 :=
  cornerCheck_leaf box_100110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt122 pt121 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_10011010101 : CornerCheck form profiles criticalQ box_10011010101 :=
  cornerCheck_split box_10011010101 false check_100110101010 check_100110101011

private theorem check_1001101010 : CornerCheck form profiles criticalQ box_1001101010 :=
  cornerCheck_split box_1001101010 true check_10011010100 check_10011010101

private def box_1001101011 : RayRectangle := box_100110101.half false true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def box_100110101100 : RayRectangle := box_10011010110.half true false

private def box_1001101011000 : RayRectangle := box_100110101100.half false false

private def pw480 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (57582505/134217728:ℚ) (2615144225922,2615144225948) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (85023831/134217728:ℚ) (4850100431344,4850100431370) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (55485353/134217728:ℚ) (2465803198397,2465803198424) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (70343767/134217728:ℚ) (3591571093889,3591571093917) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw480,pw45,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (58947537/134217728:ℚ) (2714081049685,2714081049711) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (87853103/134217728:ℚ) (5108380632291,5108380632317) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (52656081/134217728:ℚ) (2269512079660,2269512079685) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (68978735/134217728:ℚ) (3481735767291,3481735767318) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw480,pw417,![pw485,pw486,pw487,pw488]⟩

private def pw489 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap38Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-3/64:ℚ) pw489.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw489 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101011000 : CornerCheck form profiles criticalQ box_1001101011000 :=
  cornerCheck_leaf box_1001101011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt121 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1001101011001 : RayRectangle := box_100110101100.half false true

private def pw490 := cornerPower qLo qHi (30208375/67108864:ℚ) (2822076287927,2822076287954) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (43191945/67108864:ℚ) (4973640972622,4973640972648) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (26014071/67108864:ℚ) (2226765589452,2226765589477) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (34803337/67108864:ℚ) (3532105585664,3532105585692) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw58,pw417,![pw490,pw491,pw492,pw493]⟩

private def gap39Cap : ℚ := cornerSeparatedError qHi (-3/64:ℚ) (-1/32:ℚ) pw74.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw74 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101011001 : CornerCheck form profiles criticalQ box_1001101011001 :=
  cornerCheck_leaf box_1001101011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt125 pt115 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_100110101100 : CornerCheck form profiles criticalQ box_100110101100 :=
  cornerCheck_split box_100110101100 false check_1001101011000 check_1001101011001

private def box_100110101101 : RayRectangle := box_10011010110.half true true

private def box_1001101011010 : RayRectangle := box_100110101101.half false false

private def pw494 := cornerPower qLo qHi (60312569/134217728:ℚ) (2814367257481,2814367257508) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (90682375/134217728:ℚ) (5371573162960,5371573162986) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (49826809/134217728:ℚ) (2079296618114,2079296618139) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (67613703/134217728:ℚ) (3373164613269,3373164613297) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw480,pw30,![pw494,pw495,pw496,pw497]⟩

private theorem check_1001101011010 : CornerCheck form profiles criticalQ box_1001101011010 :=
  cornerCheck_leaf box_1001101011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt123 pt125 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_1001101011011 : RayRectangle := box_100110101101.half false true

private def pw498 := cornerPower qLo qHi (30890891/67108864:ℚ) (2923800618120,2923800618147) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (44606581/67108864:ℚ) (5234290777921,5234290777947) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (24599435/67108864:ℚ) (2037917307535,2037917307560) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (34120821/67108864:ℚ) (3422951599635,3422951599663) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw498,pw499,pw500,pw501]⟩

private theorem check_1001101011011 : CornerCheck form profiles criticalQ box_1001101011011 :=
  cornerCheck_leaf box_1001101011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt127 pt126 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_100110101101 : CornerCheck form profiles criticalQ box_100110101101 :=
  cornerCheck_split box_100110101101 false check_1001101011010 check_1001101011011

private theorem check_10011010110 : CornerCheck form profiles criticalQ box_10011010110 :=
  cornerCheck_split box_10011010110 true check_100110101100 check_100110101101

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private def box_100110101110 : RayRectangle := box_10011010111.half true false

private def box_1001101011100 : RayRectangle := box_100110101110.half false false

private def pw502 := cornerPower qLo qHi (61885963/134217728:ℚ) (2931618856877,2931618856905) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (84914677/134217728:ℚ) (4840235238559,4840235238585) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (51400203/134217728:ℚ) (2184319833497,2184319833522) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (70234613/134217728:ℚ) (3582741915305,3582741915333) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw73,pw417,![pw502,pw503,pw504,pw505]⟩

private theorem check_1001101011100 : CornerCheck form profiles criticalQ box_1001101011100 :=
  cornerCheck_leaf box_1001101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt126 pt117 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1001101011101 : RayRectangle := box_100110101110.half false true

private def pw506 := cornerPower qLo qHi (7919397/16777216:ℚ) (3042693400989,3042693401017) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (10430683/16777216:ℚ) (4708172961746,4708172961773) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (6346533/16777216:ℚ) (2142176331269,2142176331294) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (8857819/16777216:ℚ) (3633643764658,3633643764686) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw15,pw417,![pw506,pw507,pw508,pw509]⟩

private theorem check_1001101011101 : CornerCheck form profiles criticalQ box_1001101011101 :=
  cornerCheck_leaf box_1001101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt129 pt118 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_100110101110 : CornerCheck form profiles criticalQ box_100110101110 :=
  cornerCheck_split box_100110101110 false check_1001101011100 check_1001101011101

private def box_100110101111 : RayRectangle := box_10011010111.half true true

private def box_1001101011110 : RayRectangle := box_100110101111.half false false

private def pw510 := cornerPower qLo qHi (63250995/134217728:ℚ) (3034767025713,3034767025741) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (87743949/134217728:ℚ) (5098324594100,5098324594126) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (48570931/134217728:ℚ) (1996845792053,1996845792077) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (68869581/134217728:ℚ) (3473007297069,3473007297096) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw73,pw30,![pw510,pw511,pw512,pw513]⟩

private theorem check_1001101011110 : CornerCheck form profiles criticalQ box_1001101011110 :=
  cornerCheck_leaf box_1001101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt128 pt129 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_1001101011111 : RayRectangle := box_100110101111.half false true

private def pw514 := cornerPower qLo qHi (4045013/8388608:ℚ) (3147251597155,3147251597182) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (5392171/8388608:ℚ) (4963683714654,4963683714680) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (2996437/8388608:ℚ) (1956083717071,1956083717095) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (4343595/8388608:ℚ) (3523330685960,3523330685988) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw514,pw515,pw516,pw517]⟩

private theorem check_1001101011111 : CornerCheck form profiles criticalQ box_1001101011111 :=
  cornerCheck_leaf box_1001101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt131 pt130 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_100110101111 : CornerCheck form profiles criticalQ box_100110101111 :=
  cornerCheck_split box_100110101111 false check_1001101011110 check_1001101011111

private theorem check_10011010111 : CornerCheck form profiles criticalQ box_10011010111 :=
  cornerCheck_split box_10011010111 true check_100110101110 check_100110101111

private theorem check_1001101011 : CornerCheck form profiles criticalQ box_1001101011 :=
  cornerCheck_split box_1001101011 false check_10011010110 check_10011010111

private theorem check_100110101 : CornerCheck form profiles criticalQ box_100110101 :=
  cornerCheck_split box_100110101 false check_1001101010 check_1001101011

private theorem check_10011010 : CornerCheck form profiles criticalQ box_10011010 :=
  cornerCheck_split box_10011010 true check_100110100 check_100110101

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def box_10011011000 : RayRectangle := box_1001101100.half false false

private def pw518 := cornerPower qLo qHi (6962071/16777216:ℚ) (2480697043066,2480697043092) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (12960873/16777216:ℚ) (6642758479059,6642758479080) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (5913495/16777216:ℚ) (1915177620654,1915177620678) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (7717993/16777216:ℚ) (2920962982161,2920962982188) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw30,pw388,![pw518,pw519,pw520,pw521]⟩

private def pw522 := cornerPower qLo qHi (29317497/67108864:ℚ) (2691308512713,2691308512740) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (50374279/67108864:ℚ) (6346869466982,6346869467004) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (23026041/67108864:ℚ) (1835223019746,1835223019770) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (31499911/67108864:ℚ) (3015688493783,3015688493810) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw417,pw388,![pw522,pw523,pw524,pw525]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011011000 : CornerCheck form profiles criticalQ box_10011011000 :=
  cornerCheck_leaf box_10011011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt133 pt122 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_10011011001 : RayRectangle := box_1001101100.half false true

private def pw526 := cornerPower qLo qHi (15393355/33554432:ℚ) (2908187270502,2908187270530) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (24452533/33554432:ℚ) (6055986289636,6055986289659) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (11199051/33554432:ℚ) (1756533877732,1756533877756) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (16063925/33554432:ℚ) (3111525118343,3111525118370) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw45,pw388,![pw526,pw527,pw528,pw529]⟩

private theorem check_10011011001 : CornerCheck form profiles criticalQ box_10011011001 :=
  cornerCheck_leaf box_10011011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt134 pt123 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1001101100 : CornerCheck form profiles criticalQ box_1001101100 :=
  cornerCheck_split box_1001101100 false check_10011011000 check_10011011001

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def pw530 := cornerPower qLo qHi (16075871/33554432:ℚ) (3115193357027,3115193357054) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (25867169/33554432:ℚ) (6620604830517,6620604830538) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (9784415/33554432:ℚ) (1418091495906,1418091495927) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (15381409/33554432:ℚ) (2904610986598,2904610986625) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw45,pw13,![pw530,pw531,pw532,pw533]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw397.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw397 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001101101 : CornerCheck form profiles criticalQ box_1001101101 :=
  cornerCheck_leaf box_1001101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt104 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_100110110 : CornerCheck form profiles criticalQ box_100110110 :=
  cornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def box_100110111000 : RayRectangle := box_10011011100.half true false

private def pw534 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (15052097/33554432:ℚ) (2806666012585,2806666012612) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (23745215/33554432:ℚ) (5780696674411,5780696674435) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (11906369/33554432:ℚ) (1935590786206,1935590786230) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (16405183/33554432:ℚ) (3216940928052,3216940928080) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw45,pw534,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower qLo qHi (31573407/67108864:ℚ) (3026848283780,3026848283807) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (46021217/67108864:ℚ) (5499821684105,5499821684130) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (23184799/67108864:ℚ) (1855318493950,1855318493974) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33438305/67108864:ℚ) (3315067436083,3315067436111) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw58,pw534,![pw539,pw540,pw541,pw542]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (5/32:ℚ) pw46.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110111000 : CornerCheck form profiles criticalQ box_100110111000 :=
  cornerCheck_leaf box_100110111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt137 pt128 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_100110111001 : RayRectangle := box_10011011100.half true true

private def pw543 := cornerPower qLo qHi (32255923/67108864:ℚ) (3131207334954,3131207334982) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (47435853/67108864:ℚ) (5770170835831,5770170835855) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (21770163/67108864:ℚ) (1679124802818,1679124802841) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (32755789/67108864:ℚ) (3208463789699,3208463789727) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw58,pw388,![pw543,pw544,pw545,pw546]⟩

private def pw547 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (5/32:ℚ) (3/16:ℚ) pw547.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw547 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100110111001 : CornerCheck form profiles criticalQ box_100110111001 :=
  cornerCheck_leaf box_100110111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt135 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_10011011100 : CornerCheck form profiles criticalQ box_10011011100 :=
  cornerCheck_split box_10011011100 true check_100110111000 check_100110111001

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private def box_100110111010 : RayRectangle := box_10011011101.half false false

private def pw548 := cornerPower qLo qHi (65981059/134217728:ℚ) (3244983265788,3244983265816) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (93402493/134217728:ℚ) (5629183575405,5629183575430) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (42912387/134217728:ℚ) (1640905016202,1640905016225) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (66139517/134217728:ℚ) (3257343627711,3257343627739) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw73,pw388,![pw548,pw549,pw550,pw551]⟩

private theorem check_100110111010 : CornerCheck form profiles criticalQ box_100110111010 :=
  cornerCheck_leaf box_100110111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt139 pt131 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_100110111011 : RayRectangle := box_10011011101.half false true

private def pw552 := cornerPower qLo qHi (2107821/4194304:ℚ) (3360250963571,3360250963598) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (2872915/4194304:ℚ) (5489487683745,5489487683770) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (1321389/4194304:ℚ) (1603010994705,1603010994728) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2086483/4194304:ℚ) (3306495689081,3306495689108) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw15,pw388,![pw552,pw553,pw554,pw555]⟩

private theorem check_100110111011 : CornerCheck form profiles criticalQ box_100110111011 :=
  cornerCheck_leaf box_100110111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt140 pt132 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_10011011101 : CornerCheck form profiles criticalQ box_10011011101 :=
  cornerCheck_split box_10011011101 false check_100110111010 check_100110111011

private theorem check_1001101110 : CornerCheck form profiles criticalQ box_1001101110 :=
  cornerCheck_split box_1001101110 false check_10011011100 check_10011011101

private def box_1001101111 : RayRectangle := box_100110111.half true true

private def box_10011011110 : RayRectangle := box_1001101111.half false false

private def pw556 := cornerPower qLo qHi (33620955/67108864:ℚ) (3343813576459,3343813576486) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (50265125/67108864:ℚ) (6325085651024,6325085651047) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (18940891/67108864:ℚ) (1346648096902,1346648096923) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (31390757/67108864:ℚ) (2999142410643,2999142410670) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw556,pw557,pw558,pw559]⟩

private theorem check_10011011110 : CornerCheck form profiles criticalQ box_10011011110 :=
  cornerCheck_leaf box_10011011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt136 pt139 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_10011011111 : RayRectangle := box_1001101111.half false true

private def pw560 := cornerPower qLo qHi (4386271/8388608:ℚ) (3578354578521,3578354578549) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (6099489/8388608:ℚ) (6034576815971,6034576815995) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (2289119/8388608:ℚ) (1276577028068,1276577028089) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (4002337/8388608:ℚ) (3094786549703,3094786549730) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw560,pw561,pw562,pw563]⟩

private theorem check_10011011111 : CornerCheck form profiles criticalQ box_10011011111 :=
  cornerCheck_leaf box_10011011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt142 pt141 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1001101111 : CornerCheck form profiles criticalQ box_1001101111 :=
  cornerCheck_split box_1001101111 false check_10011011110 check_10011011111

private theorem check_100110111 : CornerCheck form profiles criticalQ box_100110111 :=
  cornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : CornerCheck form profiles criticalQ box_10011011 :=
  cornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : CornerCheck form profiles criticalQ box_1001101 :=
  cornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw564 := cornerPower qLo qHi (8668361/16777216:ℚ) (3511234600464,3511234600492) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (16497463/16777216:ℚ) (9737006101872,9737006101877) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (2376905/16777216:ℚ) (451678618283,451678618296) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (6011703/16777216:ℚ) (1965833552273,1965833552298) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw564,pw565,pw566,pw567]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt96 pt104 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw568 := cornerPower qLo qHi (7985845/16777216:ℚ) (3083256416937,3083256416965) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (15082827/16777216:ℚ) (8447259912012,8447259912025) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (3791541/16777216:ℚ) (946817246507,946817246525) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (6694219/16777216:ℚ) (2331139669599,2331139669625) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw30,pw264,![pw568,pw569,pw570,pw571]⟩

private def pw572 := cornerPower qLo qHi (17440903/33554432:ℚ) (3544735956673,3544735956700) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (28696441/33554432:ℚ) (7804523790843,7804523790859) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (6955143/33554432:ℚ) (825595203898,825595203915) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (14016377/33554432:ℚ) (2506792196874,2506792196901) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw45,pw264,![pw572,pw573,pw574,pw575]⟩

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt145 pt136 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half false false

private def pw576 := cornerPower qLo qHi (36351019/67108864:ℚ) (3784274731742,3784274731769) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (55923669/67108864:ℚ) (7490243970611,7490243970628) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (13282347/67108864:ℚ) (767309989775,767309989792) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (28660693/67108864:ℚ) (2596373295423,2596373295450) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw58,pw264,![pw576,pw577,pw578,pw579]⟩

private theorem check_1001111010 : CornerCheck form profiles criticalQ box_1001111010 :=
  cornerCheck_leaf box_1001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt146 pt142 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1001111011 : RayRectangle := box_100111101.half false true

private def box_10011110110 : RayRectangle := box_1001111011.half true false

private def pw580 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (34985987/67108864:ℚ) (3561530627543,3561530627571) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (53094397/67108864:ℚ) (6898582647464,6898582647484) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (16111619/67108864:ℚ) (1042059987415,1042059987434) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (30025725/67108864:ℚ) (2795079586388,2795079586415) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw58,pw580,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (1139225/2097152:ℚ) (3801479044513,3801479044540) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (1613287/2097152:ℚ) (6598478507361,6598478507382) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (483865/2097152:ℚ) (978426820290,978426820308) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (957927/2097152:ℚ) (2888292895925,2888292895952) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw15,pw580,![pw585,pw586,pw587,pw588]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw31.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110110 : CornerCheck form profiles criticalQ box_10011110110 :=
  cornerCheck_leaf box_10011110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt148 pt143 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_10011110111 : RayRectangle := box_1001111011.half true true

private def pw589 := cornerPower qLo qHi (4727529/8388608:ℚ) (4029545435211,4029545435239) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (6806807/8388608:ℚ) (7180757464229,7180757464248) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (1581801/8388608:ℚ) (710614971711,710614971726) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (3661079/8388608:ℚ) (2687109936398,2687109936424) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw15,pw264,![pw589,pw590,pw591,pw592]⟩

private def pw593 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw593.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw593 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110111 : CornerCheck form profiles criticalQ box_10011110111 :=
  cornerCheck_leaf box_10011110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt147 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1001111011 : CornerCheck form profiles criticalQ box_1001111011 :=
  cornerCheck_split box_1001111011 true check_10011110110 check_10011110111

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_split box_100111101 false check_1001111010 check_1001111011

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw594 := cornerPower qLo qHi (18805935/33554432:ℚ) (3994416217934,3994416217962) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (31525713/33554432:ℚ) (9058813774954,9058813774963) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (4125871/33554432:ℚ) (360838486454,360838486465) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (12651345/33554432:ℚ) (2131027111541,2131027111566) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw45,pw3,![pw594,pw595,pw596,pw597]⟩

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt144 pt146 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def pw598 := cornerPower qLo qHi (39081083/67108864:ℚ) (4244531192557,4244531192585) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (61582213/67108864:ℚ) (8726536618026,8726536618037) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (7623803/67108864:ℚ) (318296153764,318296153775) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (25930629/67108864:ℚ) (2215455603408,2215455603433) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw58,pw3,![pw598,pw599,pw600,pw601]⟩

private theorem check_1001111110 : CornerCheck form profiles criticalQ box_1001111110 :=
  cornerCheck_leaf box_1001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt151 pt147 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def box_10011111110 : RayRectangle := box_1001111111.half true false

private def pw602 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (37716051/67108864:ℚ) (4011966636026,4011966636054) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (58752941/67108864:ℚ) (8099682172444,8099682172459) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (10453075/67108864:ℚ) (524911401379,524911401393) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (27295661/67108864:ℚ) (2403128035979,2403128036005) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw58,pw602,![pw603,pw604,pw605,pw606]⟩

private def pw607 := cornerPower qLo qHi (2449079/4194304:ℚ) (4262478901149,4262478901177) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (3580233/4194304:ℚ) (7781010938878,7781010938894) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (614071/4194304:ℚ) (475819026438,475819026451) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (1745225/4194304:ℚ) (2491339080911,2491339080937) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw15,pw602,![pw607,pw608,pw609,pw610]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw281.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw281 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111110 : CornerCheck form profiles criticalQ box_10011111110 :=
  cornerCheck_leaf box_10011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt153 pt150 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_10011111111 : RayRectangle := box_1001111111.half true true

private def pw611 := cornerPower qLo qHi (5068787/8388608:ℚ) (4500208322885,4500208322912) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (7514125/8388608:ℚ) (8398864782821,8398864782834) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (874483/8388608:ℚ) (277756514316,277756514325) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (3319821/8388608:ℚ) (2301088663343,2301088663369) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw615.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw615 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111111 : CornerCheck form profiles criticalQ box_10011111111 :=
  cornerCheck_leaf box_10011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt152 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1001111111 : CornerCheck form profiles criticalQ box_1001111111 :=
  cornerCheck_split box_1001111111 true check_10011111110 check_10011111111

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 false check_100111110 check_100111111

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw616 := cornerPower qLo qHi (556967/8388608:ℚ) (135873692446,135873692453) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (16220249/8388608:ℚ) (28436879239600,28436879239803) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw616,pw617,pw616,pw616]⟩

private def pw618 := cornerPower qLo qHi (3495393/8388608:ℚ) (2496933317541,2496933317567) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (13281823/8388608:ℚ) (20716074320404,20716074320509) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (698911/8388608:ℚ) (194715557741,194715557749) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw618,pw619,pw620,pw620]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt156 pt93 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw621 := cornerPower qLo qHi (2482303/4194304:ℚ) (4354491421176,4354491421203) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (5906305/4194304:ℚ) (17203393797249,17203393797315) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (663425/4194304:ℚ) (537841288465,537841288479) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw621,pw622,pw623,pw623]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt157 pt96 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw624 := cornerPower qLo qHi (2141045/4194304:ℚ) (3444584855294,3444584855322) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (5198987/4194304:ℚ) (14054381673802,14054381673837) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (43893/4194304:ℚ) (7266994051,7266994055) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (1004683/4194304:ℚ) (1038301244523,1038301244542) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw624,pw625,pw626,pw627]⟩

private def pw628 := cornerPower qLo qHi (10033393/16777216:ℚ) (4427128601871,4427128601898) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (19326735/16777216:ℚ) (12513473279713,12513473279735) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (452367/16777216:ℚ) (32570986415,32570986419) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (4646671/16777216:ℚ) (1306952558698,1306952558719) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw30,pw35,![pw628,pw629,pw630,pw631]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt159 pt144 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw632 := cornerPower qLo qHi (21535999/33554432:ℚ) (4951767032358,4951767032384) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (37184257/33554432:ℚ) (11768034561972,11768034561988) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (1532673/33554432:ℚ) (75105916556,75105916562) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (9921281/33554432:ℚ) (1449659980906,1449659980928) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw45,pw35,![pw632,pw633,pw634,pw635]⟩

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt160 pt151 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def pw636 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (20170967/33554432:ℚ) (4463613263817,4463613263844) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (34354985/33554432:ℚ) (10380775827943,10380775827949) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (1296599/33554432:ℚ) (57615112292,57615112297) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (11286313/33554432:ℚ) (1778276254942,1778276254966) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw45,pw636,![pw637,pw638,pw639,pw640]⟩

private def pw641 := cornerPower qLo qHi (5410045/8388608:ℚ) (4989787401403,4989787401429) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (8221443/8388608:ℚ) (9686000683299,9686000683304) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (167165/8388608:ℚ) (20169756778,20169756782) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (2978563/8388608:ℚ) (1937622342261,1937622342286) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw15,pw636,![pw641,pw642,pw643,pw644]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt162 pt155 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw645 := cornerPower qLo qHi (5751303/8388608:ℚ) (5497777491152,5497777491177) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (8928761/8388608:ℚ) (11039630582195,11039630582205) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (540153/8388608:ℚ) (129430101665,129430101672) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (2637305/8388608:ℚ) (1597752553197,1597752553220) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw645,pw646,pw647,pw648]⟩

private def pw649 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw649.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw649 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt161 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw650 := cornerPower qLo qHi (11398425/16777216:ℚ) (5419064759708,5419064759734) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (22156007/16777216:ℚ) (15538834944688,15538834944737) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (3281639/16777216:ℚ) (753094477512,753094477528) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw650,pw651,pw652,pw652]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt158 pt160 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw653 := cornerPower qLo qHi (24266063/33554432:ℚ) (5982953442470,5982953442494) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (42842801/33554432:ℚ) (14730206828016,14730206828057) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (7191217/33554432:ℚ) (870448941489,870448941507) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw653,pw654,pw655,pw655]⟩

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt165 pt161 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def box_101111110 : RayRectangle := box_10111111.half true false

private def pw656 := cornerPower qLo qHi (22901031/33554432:ℚ) (5458368759682,5458368759708) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (40013529/33554432:ℚ) (13218477042111,13218477042138) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (4361945/33554432:ℚ) (394105723792,394105723804) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (8556249/33554432:ℚ) (1146510109977,1146510109996) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw45,pw63,![pw656,pw657,pw658,pw659]⟩

private def pw660 := cornerPower qLo qHi (6092561/8388608:ℚ) (6023716663702,6023716663726) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (9636079/8388608:ℚ) (12457511819317,12457511819339) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (1247471/8388608:ℚ) (487742748429,487742748442) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (2296047/8388608:ℚ) (1282706028174,1282706028195) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw15,pw63,![pw660,pw661,pw662,pw663]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw44.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111110 : CornerCheck form profiles criticalQ box_101111110 :=
  cornerCheck_leaf box_101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt167 pt164 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_101111111 : RayRectangle := box_10111111.half true true

private def pw664 := cornerPower qLo qHi (6433819/8388608:ℚ) (6567180278347,6567180278369) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (10343397/8388608:ℚ) (13937640528503,13937640528537) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (1954789/8388608:ℚ) (993959181642,993959181660) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw664,pw665,pw666,pw666]⟩

private def gap51Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw72.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw72 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111111 : CornerCheck form profiles criticalQ box_101111111 :=
  cornerCheck_leaf box_101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt166 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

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

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def pw667 := cornerPower qLo qHi (62094325/134217728:ℚ) (2947278437347,2947278437375) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (76317707/134217728:ℚ) (4086877792121,4086877792149) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (55802869/134217728:ℚ) (2488205383174,2488205383200) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (74220555/134217728:ℚ) (3910315835607,3910315835635) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw73,pw58,![pw667,pw668,pw669,pw670]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt114 pt56 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pw671 := cornerPower qLo qHi (31781769/67108864:ℚ) (3058569030732,3058569030759) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (37424247/67108864:ℚ) (3962880776501,3962880776528) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (27587465/67108864:ℚ) (2443973830821,2443973830847) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw671,pw672,pw673,pw672]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt170 pt57 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw674 := cornerPower qLo qHi (32464285/67108864:ℚ) (3163326103126,3163326103153) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (38838883/67108864:ℚ) (4202914489766,4202914489794) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (26172829/67108864:ℚ) (2248342767268,2248342767294) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (36741731/67108864:ℚ) (3848944742705,3848944742733) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw58,pw45,![pw674,pw675,pw676,pw677]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt118 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pw678 := cornerPower qLo qHi (16625491/33554432:ℚ) (3285681097204,3285681097231) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (17977517/33554432:ℚ) (3719145526641,3719145526669) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (13479763/33554432:ℚ) (2356392602546,2356392602572) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (19026093/33554432:ℚ) (4068785562761,4068785562788) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw45,pw58,![pw678,pw679,pw680,pw681]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt171 pt59 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw682 := cornerPower qLo qHi (16966749/33554432:ℚ) (3393214888457,3393214888485) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (18684835/33554432:ℚ) (3953724871701,3953724871729) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (12772445/33554432:ℚ) (2163448229695,2163448229720) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw682,pw683,pw684,pw683]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt172 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw685 := cornerPower qLo qHi (9217981/16777216:ℚ) (3870583800015,3870583800043) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (8607811/16777216:ℚ) (3472440387061,3472440387089) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (6072253/16777216:ℚ) (1997307998075,1997307998099) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (9656387/16777216:ℚ) (4166383106336,4166383106364) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw30,pw45,![pw685,pw686,pw687,pw688]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt174 pt61 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def pw689 := cornerPower qLo qHi (63459357/134217728:ℚ) (3050627404395,3050627404423) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (79146979/134217728:ℚ) (4329605934339,4329605934366) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (52973597/134217728:ℚ) (2291240752904,2291240752929) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (72855523/134217728:ℚ) (3796945093256,3796945093283) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw73,pw45,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (64824389/134217728:ℚ) (3155285072193,3155285072221) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (81976251/134217728:ℚ) (4577463910124,4577463910151) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (50144325/134217728:ℚ) (2100336628741,2100336628766) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (71490491/134217728:ℚ) (3684810154634,3684810154661) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw73,pw417,![pw693,pw694,pw695,pw696]⟩

private theorem check_1100000010000 : CornerCheck form profiles criticalQ box_1100000010000 :=
  cornerCheck_leaf box_1100000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt130 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private def pw697 := cornerPower qLo qHi (33146801/67108864:ℚ) (3269379501925,3269379501953) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (40253519/67108864:ℚ) (4448118098102,4448118098130) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (24758193/67108864:ℚ) (2058802299182,2058802299207) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (36059215/67108864:ℚ) (3736240118343,3736240118371) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw58,pw417,![pw697,pw698,pw699,pw700]⟩

private theorem check_1100000010001 : CornerCheck form profiles criticalQ box_1100000010001 :=
  cornerCheck_leaf box_1100000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt177 pt172 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def pw701 := cornerPower qLo qHi (33829317/67108864:ℚ) (3376718080248,3376718080276) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (41668155/67108864:ℚ) (4698415382150,4698415382177) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (23343557/67108864:ℚ) (1875494623111,1875494623135) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (35376699/67108864:ℚ) (3624776524754,3624776524781) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw701,pw702,pw703,pw704]⟩

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_leaf box_110000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt132 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw705 := cornerPower qLo qHi (17649265/33554432:ℚ) (3612090176508,3612090176536) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (20099471/33554432:ℚ) (4438563139290,4438563139317) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (11357809/33554432:ℚ) (1796163814304,1796163814328) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (18002319/33554432:ℚ) (3727281215527,3727281215554) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw45,pw30,![pw705,pw706,pw707,pw708]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt179 pt174 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw709 := cornerPower qLo qHi (9559239/16777216:ℚ) (4100143795290,4100143795317) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (9315129/16777216:ℚ) (3935436522933,3935436522960) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (5364935/16777216:ℚ) (1641334919440,1641334919463) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw709,pw710,pw711,pw710]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt180 pt175 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def box_110000010000 : RayRectangle := box_11000001000.half false false

private def pw712 := cornerPower qLo qHi (66189421/134217728:ℚ) (3261239930754,3261239930781) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (84805523/134217728:ℚ) (4830377461050,4830377461077) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (47315053/134217728:ℚ) (1915632758378,1915632758402) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (70125459/134217728:ℚ) (3573920759772,3573920759800) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw73,pw30,![pw712,pw713,pw714,pw715]⟩

private def pw716 := cornerPower qLo qHi (68919485/134217728:ℚ) (3476996853642,3476996853670) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (90464067/134217728:ℚ) (5351091687093,5351091687119) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (41656509/134217728:ℚ) (1565444737615,1565444737637) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (67395395/134217728:ℚ) (3355918908259,3355918908286) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw73,pw388,![pw716,pw717,pw718,pw719]⟩

private theorem check_110000010000 : CornerCheck form profiles criticalQ box_110000010000 :=
  cornerCheck_leaf box_110000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt141 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_110000010001 : RayRectangle := box_11000001000.half false true

private def pw720 := cornerPower qLo qHi (35194349/67108864:ℚ) (3595207773496,3595207773524) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (44497427/67108864:ℚ) (5214004306740,5214004306765) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (20514285/67108864:ℚ) (1528208286682,1528208286705) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (34011667/67108864:ℚ) (3405612233783,3405612233811) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw58,pw388,![pw720,pw721,pw722,pw723]⟩

private theorem check_110000010001 : CornerCheck form profiles criticalQ box_110000010001 :=
  cornerCheck_leaf box_110000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt183 pt179 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_split box_11000001000 false check_110000010000 check_110000010001

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw724 := cornerPower qLo qHi (18331781/33554432:ℚ) (3835973989319,3835973989347) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (21514107/33554432:ℚ) (4943791302192,4943791302218) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (9943173/33554432:ℚ) (1454733192075,1454733192097) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (17319803/33554432:ℚ) (3505805066585,3505805066612) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw45,pw388,![pw724,pw725,pw726,pw727]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt184 pt180 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def box_11000001010 : RayRectangle := box_1100000101.half false false

private def pw728 := cornerPower qLo qHi (36559381/67108864:ℚ) (3818712141729,3818712141757) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (47326699/67108864:ℚ) (5749140407355,5749140407379) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (17685013/67108864:ℚ) (1207897632361,1207897632381) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (32646635/67108864:ℚ) (3191534293425,3191534293453) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw728,pw729,pw730,pw731]⟩

private theorem check_11000001010 : CornerCheck form profiles criticalQ box_11000001010 :=
  cornerCheck_leaf box_11000001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt143 pt184 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_11000001011 : RayRectangle := box_1100000101.half false true

private def pw732 := cornerPower qLo qHi (19014297/33554432:ℚ) (4064788047089,4064788047117) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (22928743/33554432:ℚ) (5468841211105,5468841211130) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (8528537/33554432:ℚ) (1140630215207,1140630215226) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (16637287/33554432:ℚ) (3289376780872,3289376780899) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw45,pw13,![pw732,pw733,pw734,pw735]⟩

private theorem check_11000001011 : CornerCheck form profiles criticalQ box_11000001011 :=
  cornerCheck_leaf box_11000001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt184 pt186 pt185 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_split box_1100000101 false check_11000001010 check_11000001011

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private def pw736 := cornerPower qLo qHi (9900497/16777216:ℚ) (4334548773424,4334548773452) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (10022447/16777216:ℚ) (4419475982198,4419475982225) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (4657617/16777216:ℚ) (1311835610796,1311835610817) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (8973871/16777216:ℚ) (3709387236054,3709387236082) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw30,pw388,![pw736,pw737,pw738,pw739]⟩

private theorem check_1100000110 : CornerCheck form profiles criticalQ box_1100000110 :=
  cornerCheck_leaf box_1100000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt185 pt181 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1100000111 : RayRectangle := box_110000011.half true true

private def pw740 := cornerPower qLo qHi (10241755/16777216:ℚ) (4573728690931,4573728690958) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (10729765/16777216:ℚ) (4923928386872,4923928386899) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (3950299/16777216:ℚ) (1010417870021,1010417870039) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (8632613/16777216:ℚ) (3488311722370,3488311722398) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw740,pw741,pw742,pw743]⟩

private theorem check_1100000111 : CornerCheck form profiles criticalQ box_1100000111 :=
  cornerCheck_leaf box_1100000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt187 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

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

private def box_11000010000 : RayRectangle := box_1100001000.half true false

private def pw744 := cornerPower qLo qHi (1130919/2097152:ℚ) (3757643543954,3757643543982) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (1031769/2097152:ℚ) (3249049806849,3249049806876) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (803239/2097152:ℚ) (2184797602394,2184797602420) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (1228377/2097152:ℚ) (4283670051735,4283670051762) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw744,pw745,pw746,pw747]⟩

private def pw748 := cornerPower qLo qHi (19222659/33554432:ℚ) (4135612423529,4135612423556) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (14331773/33554432:ℚ) (2596782946267,2596782946293) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (12931203/33554432:ℚ) (2206224250402,2206224250428) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (20623229/33554432:ℚ) (4623274307094,4623274307121) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw388,pw15,![pw748,pw749,pw750,pw751]⟩

private def pw752 := cornerPower qLo qHi (19563917/33554432:ℚ) (4252581731146,4252581731173) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (15039091/33554432:ℚ) (2802823222290,2802823222317) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (12223885/33554432:ℚ) (2018038914969,2018038914994) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (20281971/33554432:ℚ) (4502608844882,4502608844909) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw388,pw58,![pw752,pw753,pw754,pw755]⟩

private theorem check_11000010000 : CornerCheck form profiles criticalQ box_11000010000 :=
  cornerCheck_leaf box_11000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt190 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000010001 : RayRectangle := box_1100001000.half true true

private def pw756 := cornerPower qLo qHi (19905175/33554432:ℚ) (4370750704384,4370750704412) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (15746409/33554432:ℚ) (3014612282603,3014612282630) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (11516567/33554432:ℚ) (1836119122167,1836119122191) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (19940713/33554432:ℚ) (4383125233388,4383125233415) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw388,pw45,![pw756,pw757,pw758,pw759]⟩

private theorem check_11000010001 : CornerCheck form profiles criticalQ box_11000010001 :=
  cornerCheck_leaf box_11000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt175 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_split box_1100001000 true check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def box_11000010010 : RayRectangle := box_1100001001.half true false

private def pw760 := cornerPower qLo qHi (10516565/16777216:ℚ) (4769762112617,4769762112644) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (6784939/16777216:ℚ) (2381409245865,2381409245891) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (5797973/16777216:ℚ) (1856218204778,1856218204802) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (10454955/16777216:ℚ) (4725549353589,4725549353616) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw760,pw761,pw762,pw763]⟩

private theorem check_11000010010 : CornerCheck form profiles criticalQ box_11000010010 :=
  cornerCheck_leaf box_11000010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt192 pt64 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000010011 : RayRectangle := box_1100001001.half true true

private def pw764 := cornerPower qLo qHi (5343597/8388608:ℚ) (4893000530512,4893000530539) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (3569299/8388608:ℚ) (2581126970593,2581126970620) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (2722157/8388608:ℚ) (1679991987563,1679991987586) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (5142163/8388608:ℚ) (4603897364910,4603897364937) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw13,pw45,![pw764,pw765,pw766,pw767]⟩

private theorem check_11000010011 : CornerCheck form profiles criticalQ box_11000010011 :=
  cornerCheck_leaf box_11000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt193 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_split box_1100001001 true check_11000010010 check_11000010011

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pw768 := cornerPower qLo qHi (2757113/4194304:ℚ) (5142938971998,5142938972024) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (1961479/4194304:ℚ) (2998068382784,2998068382811) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (1184249/4194304:ℚ) (1347447471292,1347447471313) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (2485767/4194304:ℚ) (4364126531893,4364126531920) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw768,pw769,pw770,pw771]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt181 pt195 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw772 := cornerPower qLo qHi (1463871/2097152:ℚ) (5656455808619,5656455808644) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (1157569/2097152:ℚ) (3898953801901,3898953801928) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (415295/2097152:ℚ) (767959540100,767959540116) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw772,pw773,pw774,pw773]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt189 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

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

private def pw775 := cornerPower qLo qHi (71649549/134217728:ℚ) (3697812562318,3697812562346) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (96122611/134217728:ℚ) (5891220574936,5891220574960) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (35997965/134217728:ℚ) (1242062125486,1242062125506) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (64665331/134217728:ℚ) (3143023030498,3143023030525) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw73,pw13,![pw775,pw776,pw777,pw778]⟩

private def pw779 := cornerPower qLo qHi (74379613/134217728:ℚ) (3923606117669,3923606117697) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (101781155/134217728:ℚ) (6450280931104,6450280931126) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (30339421/134217728:ℚ) (947168191515,947168191533) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (61935267/134217728:ℚ) (2935321549618,2935321549645) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw73,pw580,![pw779,pw780,pw781,pw782]⟩

private theorem check_110001000000 : CornerCheck form profiles criticalQ box_110001000000 :=
  cornerCheck_leaf box_110001000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt149 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_110001000001 : RayRectangle := box_11000100000.half false true

private def pw783 := cornerPower qLo qHi (37924413/67108864:ℚ) (4047152583014,4047152583042) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (50155971/67108864:ℚ) (6303329489153,6303329489175) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (14855741/67108864:ℚ) (916285749552,916285749570) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (31281603/67108864:ℚ) (2982629949237,2982629949264) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw58,pw580,![pw783,pw784,pw785,pw786]⟩

private theorem check_110001000001 : CornerCheck form profiles criticalQ box_110001000001 :=
  cornerCheck_leaf box_110001000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt198 pt199 pt186 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_11000100000 : CornerCheck form profiles criticalQ box_11000100000 :=
  cornerCheck_split box_11000100000 false check_110001000000 check_110001000001

private def box_11000100001 : RayRectangle := box_1100010000.half true true

private def box_110001000010 : RayRectangle := box_11000100001.half false false

private def pw787 := cornerPower qLo qHi (77109677/134217728:ℚ) (4154300833162,4154300833190) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (107439699/134217728:ℚ) (7027828270133,7027828270153) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (24680877/134217728:ℚ) (682873792915,682873792931) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (59205203/134217728:ℚ) (2732908339058,2732908339085) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw73,pw264,![pw787,pw788,pw789,pw790]⟩

private theorem check_110001000010 : CornerCheck form profiles criticalQ box_110001000010 :=
  cornerCheck_leaf box_110001000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt199 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_110001000011 : RayRectangle := box_11000100001.half false true

private def pw791 := cornerPower qLo qHi (39289445/67108864:ℚ) (4280454544241,4280454544268) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (52985243/67108864:ℚ) (6876117538327,6876117538347) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (12026469/67108864:ℚ) (655542454706,655542454721) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (29916571/67108864:ℚ) (2778991771107,2778991771133) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw58,pw264,![pw791,pw792,pw793,pw794]⟩

private theorem check_110001000011 : CornerCheck form profiles criticalQ box_110001000011 :=
  cornerCheck_leaf box_110001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt199 pt201 pt200 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11000100001 : CornerCheck form profiles criticalQ box_11000100001 :=
  cornerCheck_split box_11000100001 false check_110001000010 check_110001000011

private theorem check_1100010000 : CornerCheck form profiles criticalQ box_1100010000 :=
  cornerCheck_split box_1100010000 true check_11000100000 check_11000100001

private def box_1100010001 : RayRectangle := box_110001000.half false true

private def box_11000100010 : RayRectangle := box_1100010001.half true false

private def pw795 := cornerPower qLo qHi (19696813/33554432:ℚ) (4298458091065,4298458091093) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (24343379/33554432:ℚ) (6013195338977,6013195339001) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (7113901/33554432:ℚ) (855662645423,855662645440) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (15954771/33554432:ℚ) (3078081327543,3078081327570) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw45,pw580,![pw795,pw796,pw797,pw798]⟩

private theorem check_11000100010 : CornerCheck form profiles criticalQ box_11000100010 :=
  cornerCheck_leaf box_11000100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt200 pt187 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11000100011 : RayRectangle := box_1100010001.half true true

private def pw799 := cornerPower qLo qHi (20379329/33554432:ℚ) (4536913543283,4536913543311) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (25758015/33554432:ℚ) (6576379533554,6576379533576) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (5699265/33554432:ℚ) (602127097798,602127097812) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (15272255/33554432:ℚ) (2872008760199,2872008760226) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw45,pw264,![pw799,pw800,pw801,pw802]⟩

private theorem check_11000100011 : CornerCheck form profiles criticalQ box_11000100011 :=
  cornerCheck_leaf box_11000100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt200 pt202 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1100010001 : CornerCheck form profiles criticalQ box_1100010001 :=
  cornerCheck_split box_1100010001 true check_11000100010 check_11000100011

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_split box_110001000 false check_1100010000 check_1100010001

private def box_110001001 : RayRectangle := box_11000100.half false true

private def box_1100010010 : RayRectangle := box_110001001.half true false

private def pw803 := cornerPower qLo qHi (10583013/16777216:ℚ) (4817616841349,4817616841376) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (11437083/16777216:ℚ) (5448223466193,5448223466218) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (3242981/16777216:ℚ) (739081976770,739081976786) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (8291355/16777216:ℚ) (3272290690894,3272290690922) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw30,pw580,![pw803,pw804,pw805,pw806]⟩

private theorem check_1100010010 : CornerCheck form profiles criticalQ box_1100010010 :=
  cornerCheck_leaf box_1100010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt187 pt203 pt189 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1100010011 : RayRectangle := box_110001001.half true true

private def pw807 := cornerPower qLo qHi (10924271/16777216:ℚ) (5066149592687,5066149592713) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (12144401/16777216:ℚ) (5991841884686,5991841884710) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (2535663/16777216:ℚ) (500420184348,500420184361) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (7950097/16777216:ℚ) (3061409499158,3061409499186) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw30,pw264,![pw807,pw808,pw809,pw810]⟩

private theorem check_1100010011 : CornerCheck form profiles criticalQ box_1100010011 :=
  cornerCheck_leaf box_1100010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt203 pt204 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_split box_110001001 true check_1100010010 check_1100010011

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def box_110001010 : RayRectangle := box_11000101.half false false

private def box_1100010100 : RayRectangle := box_110001010.half false false

private def box_11000101000 : RayRectangle := box_1100010100.half true false

private def pw811 := cornerPower qLo qHi (40654477/67108864:ℚ) (4518547177588,4518547177615) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (55814515/67108864:ℚ) (7467085446008,7467085446025) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (9197197/67108864:ℚ) (428528978140,428528978152) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (28551539/67108864:ℚ) (2580718233057,2580718233083) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw58,pw602,![pw811,pw812,pw813,pw814]⟩

private theorem check_11000101000 : CornerCheck form profiles criticalQ box_11000101000 :=
  cornerCheck_leaf box_11000101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt154 pt202 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11000101001 : RayRectangle := box_1100010100.half true true

private def pw815 := cornerPower qLo qHi (42019509/67108864:ℚ) (4761363036821,4761363036848) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (58643787/67108864:ℚ) (8075844661838,8075844661852) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (6367925/67108864:ℚ) (239292433745,239292433754) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (27186507/67108864:ℚ) (2387914386587,2387914386613) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw58,pw3,![pw815,pw816,pw817,pw818]⟩

private theorem check_11000101001 : CornerCheck form profiles criticalQ box_11000101001 :=
  cornerCheck_leaf box_11000101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1100010100 : CornerCheck form profiles criticalQ box_1100010100 :=
  cornerCheck_split box_1100010100 true check_11000101000 check_11000101001

private def box_1100010101 : RayRectangle := box_110001010.half false true

private def box_11000101010 : RayRectangle := box_1100010101.half true false

private def pw819 := cornerPower qLo qHi (21061845/33554432:ℚ) (4780087205650,4780087205677) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (27172651/33554432:ℚ) (7157957155991,7157957156011) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (4284629/33554432:ℚ) (383091396263,383091396275) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (14589739/33554432:ℚ) (2671254759301,2671254759328) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw45,pw602,![pw819,pw820,pw821,pw822]⟩

private theorem check_11000101010 : CornerCheck form profiles criticalQ box_11000101010 :=
  cornerCheck_leaf box_11000101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt202 pt207 pt204 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11000101011 : RayRectangle := box_1100010101.half true true

private def pw823 := cornerPower qLo qHi (21744361/33554432:ℚ) (5027914992684,5027914992710) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (28587287/33554432:ℚ) (7757524280796,7757524280812) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (2869993/33554432:ℚ) (202986704827,202986704836) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (13907223/33554432:ℚ) (2475921260231,2475921260257) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw45,pw3,![pw823,pw824,pw825,pw826]⟩

private theorem check_11000101011 : CornerCheck form profiles criticalQ box_11000101011 :=
  cornerCheck_leaf box_11000101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt207 pt208 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1100010101 : CornerCheck form profiles criticalQ box_1100010101 :=
  cornerCheck_split box_1100010101 true check_11000101010 check_11000101011

private theorem check_110001010 : CornerCheck form profiles criticalQ box_110001010 :=
  cornerCheck_split box_110001010 false check_1100010100 check_1100010101

private def box_110001011 : RayRectangle := box_11000101.half false true

private def box_1100010110 : RayRectangle := box_110001011.half true false

private def pw827 := cornerPower qLo qHi (11265529/16777216:ℚ) (5319266153159,5319266153185) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (12851719/16777216:ℚ) (6554307933134,6554307933155) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (1828345/16777216:ℚ) (298000662327,298000662337) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (7608839/16777216:ℚ) (2855758629727,2855758629754) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw30,pw602,![pw827,pw828,pw829,pw830]⟩

private theorem check_1100010110 : CornerCheck form profiles criticalQ box_1100010110 :=
  cornerCheck_leaf box_1100010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt204 pt209 pt206 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1100010111 : RayRectangle := box_110001011.half true true

private def pw831 := cornerPower qLo qHi (11606787/16777216:ℚ) (5576908361402,5576908361427) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (13559037/16777216:ℚ) (7135183620413,7135183620432) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (1121027/16777216:ℚ) (137247520021,137247520028) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (7267581/16777216:ℚ) (2655434238880,2655434238907) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw831,pw832,pw833,pw834]⟩

private theorem check_1100010111 : CornerCheck form profiles criticalQ box_1100010111 :=
  cornerCheck_leaf box_1100010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt209 pt210 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_110001011 : CornerCheck form profiles criticalQ box_110001011 :=
  cornerCheck_split box_110001011 true check_1100010110 check_1100010111

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_split box_11000101 false check_110001010 check_110001011

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def pw835 := cornerPower qLo qHi (3098371/4194304:ℚ) (6187788380750,6187788380773) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (2668797/4194304:ℚ) (4884291172225,4884291172251) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (476931/4194304:ℚ) (318765644281,318765644291) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (2144509/4194304:ℚ) (3453422028834,3453422028862) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw13,pw264,![pw835,pw836,pw837,pw838]⟩

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_leaf box_11000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt189 pt206 pt197 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw839 := cornerPower qLo qHi (408625/524288:ℚ) (6736522418723,6736522418744) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (377807/524288:ℚ) (5949219148765,5949219148789) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (15409/524288:ℚ) (37338909774,37338909779) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (246735/524288:ℚ) (3028166214050,3028166214077) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw839,pw840,pw841,pw842]⟩

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_leaf box_11000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt206 pt212 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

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

private def box_1100100000 : RayRectangle := box_110010000.half true false

private def pw843 := cornerPower qLo qHi (5992889/8388608:ℚ) (5868274431279,5868274431303) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (2657863/8388608:ℚ) (1617537595359,1617537595382) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (2585017/8388608:ℚ) (1547836819310,1547836819333) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (5541447/8388608:ℚ) (5183236281109,5183236281135) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw264,pw58,![pw843,pw844,pw845,pw846]⟩

private theorem check_1100100000 : CornerCheck form profiles criticalQ box_1100100000 :=
  cornerCheck_leaf box_1100100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt194 pt69 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1100100001 : RayRectangle := box_110010000.half true true

private def pw847 := cornerPower qLo qHi (12156407/16777216:ℚ) (6001233215007,6001233215030) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (5669385/16777216:ℚ) (1791393999931,1791393999955) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (4816375/16777216:ℚ) (1383410140235,1383410140256) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (10912265/16777216:ℚ) (5057327670349,5057327670376) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw264,pw45,![pw847,pw848,pw849,pw850]⟩

private theorem check_1100100001 : CornerCheck form profiles criticalQ box_1100100001 :=
  cornerCheck_leaf box_1100100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt195 pt215 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_split box_110010000 true check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw851 := cornerPower qLo qHi (12497665/16777216:ℚ) (6270433037324,6270433037346) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (6376703/16777216:ℚ) (2158339108950,2158339108975) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (4109057/16777216:ℚ) (1075531684294,1075531684313) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (10571007/16777216:ℚ) (4808957275713,4808957275740) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw264,pw30,![pw851,pw852,pw853,pw854]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt195 pt196 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw855 := cornerPower qLo qHi (6983439/8388608:ℚ) (7478326183914,7478326183931) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (2453745/8388608:ℚ) (1425119131396,1425119131418) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (1740559/8388608:ℚ) (826930075679,826930075696) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (5599473/8388608:ℚ) (5269523325647,5269523325673) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw855,pw856,pw857,pw858]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt217 pt70 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw859 := cornerPower qLo qHi (13180181/16777216:ℚ) (6821788854546,6821788854566) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (7791339/16777216:ℚ) (2965081506464,2965081506491) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (2694421/16777216:ℚ) (550980837157,550980837171) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (9888491/16777216:ℚ) (4326220592748,4326220592775) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw264,pw13,![pw859,pw860,pw861,pw862]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt196 pt197 pt217 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw863 := cornerPower qLo qHi (7324697/8388608:ℚ) (8065760723267,8065760723282) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (3161063/8388608:ℚ) (2129133765480,2129133765506) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (1033241/8388608:ℚ) (361822190423,361822190434) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (5258215/8388608:ℚ) (4769665067444,4769665067471) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw863,pw864,pw865,pw866]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt217 pt219 pt218 pt220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def pw867 := cornerPower qLo qHi (8007213/8388608:ℚ) (9289027643071,9289027643078) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (4575699/8388608:ℚ) (3826365339661,3826365339689) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (381395/8388608:ℚ) (74555761670,74555761676) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw867,pw868,pw869,pw868]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt197 pt214 pt220 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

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

private def pw870 := cornerPower qLo qHi (23109393/33554432:ℚ) (5537290757008,5537290757033) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (31416559/33554432:ℚ) (9009151704102,9009151704111) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (40721/33554432:ℚ) (238978034,238978037) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (12542191/33554432:ℚ) (2101959303343,2101959303368) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw45,pw636,![pw870,pw871,pw872,pw873]⟩

private theorem check_110100000 : CornerCheck form profiles criticalQ box_110100000 :=
  cornerCheck_leaf box_110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt163 pt210 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_110100001 : RayRectangle := box_11010000.half true true

private def pw874 := cornerPower qLo qHi (24474425/33554432:ℚ) (6064581948147,6064581948170) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (34245831/33554432:ℚ) (10328548867833,10328548867838) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (2788551/33554432:ℚ) (193933128223,193933128231) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (11177159/33554432:ℚ) (1751094724487,1751094724510) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw45,pw35,![pw874,pw875,pw876,pw877]⟩

private theorem check_110100001 : CornerCheck form profiles criticalQ box_110100001 :=
  cornerCheck_leaf box_110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt222 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_split box_11010000 true check_110100000 check_110100001

private def box_11010001 : RayRectangle := box_1101000.half false true

private def box_110100010 : RayRectangle := box_11010001.half true false

private def pw878 := cornerPower qLo qHi (12289303/16777216:ℚ) (6105549115262,6105549115285) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (14973673/16777216:ℚ) (8350572353616,8350572353629) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (293609/16777216:ℚ) (16417207639,16417207643) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (6585065/16777216:ℚ) (2271181806142,2271181806168) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw30,pw636,![pw878,pw879,pw880,pw881]⟩

private theorem check_110100010 : CornerCheck form profiles criticalQ box_110100010 :=
  cornerCheck_leaf box_110100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt210 pt222 pt212 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_110100011 : RayRectangle := box_11010001.half true true

private def pw882 := cornerPower qLo qHi (12971819/16777216:ℚ) (6651652453828,6651652453849) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (16388309/16777216:ℚ) (9635094200869,9635094200874) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (1708245/16777216:ℚ) (267576624869,267576624878) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (5902549/16777216:ℚ) (1909561919173,1909561919198) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw30,pw35,![pw882,pw883,pw884,pw885]⟩

private theorem check_110100011 : CornerCheck form profiles criticalQ box_110100011 :=
  cornerCheck_leaf box_110100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt222 pt223 pt224 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_split box_11010001 true check_110100010 check_110100011

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw886 := cornerPower qLo qHi (1805129/2097152:ℚ) (7884689620200,7884689620216) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (1864887/2097152:ℚ) (8302382779592,8302382779605) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (292023/2097152:ℚ) (439475570897,439475570909) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (816311/2097152:ℚ) (2241419592655,2241419592681) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw886,pw887,pw888,pw889]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt212 pt225 pt214 pt226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def box_11010100 : RayRectangle := box_1101010.half false false

private def box_110101000 : RayRectangle := box_11010100.half true false

private def pw890 := cornerPower qLo qHi (25839457/33554432:ℚ) (6609366559420,6609366559442) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (37075103/33554432:ℚ) (11713329150695,11713329150710) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (5617823/33554432:ℚ) (588546647513,588546647527) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (9812127/33554432:ℚ) (1424462614982,1424462615004) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw45,pw63,![pw890,pw891,pw892,pw893]⟩

private theorem check_110101000 : CornerCheck form profiles criticalQ box_110101000 :=
  cornerCheck_leaf box_110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt168 pt223 pt227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_110101001 : RayRectangle := box_11010100.half true true

private def box_1101010010 : RayRectangle := box_110101001.half false false

private def pw894 := cornerPower qLo qHi (50209701/67108864:ℚ) (6314035291762,6314035291785) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (75619419/67108864:ℚ) (12083305955883,12083305955902) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (10607707/67108864:ℚ) (537271771876,537271771890) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (18996315/67108864:ℚ) (1352898988310,1352898988331) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw58,pw63,![pw894,pw895,pw896,pw897]⟩

private def pw898 := cornerPower qLo qHi (52939765/67108864:ℚ) (6866765642555,6866765642576) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (81277963/67108864:ℚ) (13547453343658,13547453343688) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (16266251/67108864:ℚ) (1057955981554,1057955981573) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw58,pw0,![pw898,pw899,pw900,pw900]⟩

private theorem check_1101010010 : CornerCheck form profiles criticalQ box_1101010010 :=
  cornerCheck_leaf box_1101010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt169 pt228 pt229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private def box_1101010011 : RayRectangle := box_110101001.half false true

private def pw901 := cornerPower qLo qHi (27204489/33554432:ℚ) (7171254675496,7171254675515) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (39904375/33554432:ℚ) (13161370425107,13161370425134) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (8447095/33554432:ℚ) (1123414643133,1123414643153) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw901,pw902,pw903,pw903]⟩

private theorem check_1101010011 : CornerCheck form profiles criticalQ box_1101010011 :=
  cornerCheck_leaf box_1101010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt228 pt229 pt227 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_110101001 : CornerCheck form profiles criticalQ box_110101001 :=
  cornerCheck_split box_110101001 false check_1101010010 check_1101010011

private theorem check_11010100 : CornerCheck form profiles criticalQ box_11010100 :=
  cornerCheck_split box_11010100 true check_110101000 check_110101001

private def box_11010101 : RayRectangle := box_1101010.half false true

private def box_110101010 : RayRectangle := box_11010101.half true false

private def pw904 := cornerPower qLo qHi (13654335/16777216:ℚ) (7214830739333,7214830739352) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (17802945/16777216:ℚ) (10986202025006,10986202025016) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (3122881/16777216:ℚ) (696172254356,696172254372) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (5220033/16777216:ℚ) (1571629158691,1571629158714) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw30,pw63,![pw904,pw905,pw906,pw907]⟩

private theorem check_110101010 : CornerCheck form profiles criticalQ box_110101010 :=
  cornerCheck_leaf box_110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt223 pt227 pt225 pt231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_110101011 : RayRectangle := box_11010101.half true true

private def pw908 := cornerPower qLo qHi (14336851/16777216:ℚ) (7794724197620,7794724197636) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (19217581/16777216:ℚ) (12401642985820,12401642985841) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (4537517/16777216:ℚ) (1258627484364,1258627484385) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw908,pw909,pw910,pw910]⟩

private theorem check_110101011 : CornerCheck form profiles criticalQ box_110101011 :=
  cornerCheck_leaf box_110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt227 pt230 pt231 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11010101 : CornerCheck form profiles criticalQ box_11010101 :=
  cornerCheck_split box_11010101 true check_110101010 check_110101011

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_split box_1101010 false check_11010100 check_11010101

private def box_1101011 : RayRectangle := box_110101.half false true

private def box_11010110 : RayRectangle := box_1101011.half true false

private def pw911 := cornerPower qLo qHi (3780887/4194304:ℚ) (8483435301041,8483435301054) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (4083433/4194304:ℚ) (9584286791196,9584286791202) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (937705/4194304:ℚ) (930750815280,930750815297) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (1461993/4194304:ℚ) (1881652860121,1881652860145) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw13,pw63,![pw911,pw912,pw913,pw914]⟩

private theorem check_11010110 : CornerCheck form profiles criticalQ box_11010110 :=
  cornerCheck_leaf box_11010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt225 pt231 pt226 pt233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_11010111 : RayRectangle := box_1101011.half true true

private def pw915 := cornerPower qLo qHi (987879/1048576:ℚ) (9098201640881,9098201640890) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (1109273/1048576:ℚ) (10932869193929,10932869193938) (by decide +kernel)

private def pw917 := cornerPower qLo qHi (322841/1048576:ℚ) (1545665048217,1545665048239) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw915,pw916,pw917,pw917]⟩

private theorem check_11010111 : CornerCheck form profiles criticalQ box_11010111 :=
  cornerCheck_leaf box_11010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt231 pt232 pt233 pt234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_split box_1101011 true check_11010110 check_11010111

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw918 := cornerPower qLo qHi (8689729/8388608:ℚ) (10574888878049,10574888878056) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (5990335/8388608:ℚ) (5864311104095,5864311104119) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (1796031/8388608:ℚ) (869088548029,869088548046) (by decide +kernel)

private def pw921 := cornerPower qLo qHi (3893183/8388608:ℚ) (2962082475871,2962082475898) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw918,pw919,pw920,pw921]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt214 pt226 pt221 pt235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half true true

private def pw922 := cornerPower qLo qHi (9372245/8388608:ℚ) (11921251783048,11921251783065) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (7404971/8388608:ℚ) (8206312821888,8206312821902) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (3210667/8388608:ℚ) (2182331104759,2182331104784) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw922,pw923,pw924,pw924]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt226 pt234 pt235 pt236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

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

private def pw925 := cornerPower qLo qHi (2113163/2097152:ℚ) (10121276097772,10121276097776) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (246133/2097152:ℚ) (335162707799,335162707809) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (278155/2097152:ℚ) (406859241076,406859241088) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (1556853/2097152:ℚ) (6236399162579,6236399162602) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw35,pw30,![pw925,pw926,pw927,pw928]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt218 pt76 pt237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw929 := cornerPower qLo qHi (4396955/4194304:ℚ) (10776537286764,10776537286773) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (845925/4194304:ℚ) (790553241369,790553241386) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (202651/4194304:ℚ) (82097544446,82097544452) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (2943077/4194304:ℚ) (5703486211816,5703486211841) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw929,pw930,pw931,pw932]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt218 pt220 pt237 pt238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def pw933 := cornerPower qLo qHi (8282023/8388608:ℚ) (9799365612856,9799365612861) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (630873/8388608:ℚ) (165539494314,165539494321) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (1466279/8388608:ℚ) (630134484086,630134484100) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (6398041/8388608:ℚ) (6509392278269,6509392278291) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw35,pw45,![pw933,pw934,pw935,pw936]⟩

private def pw937 := cornerPower qLo qHi (2437809/2097152:ℚ) (12694296256464,12694296256488) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (209585/2097152:ℚ) (259782574182,259782574191) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (1756495/2097152:ℚ) (7550658803492,7550658803509) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw937,pw938,pw938,pw939]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt239 pt80 pt240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw940 := cornerPower qLo qHi (9921865/8388608:ℚ) (13048157079386,13048157079413) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (484681/8388608:ℚ) (109004817824,109004817831) (by decide +kernel)

private def pw942 := cornerPower qLo qHi (6855351/8388608:ℚ) (7262093954231,7262093954249) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw940,pw941,pw941,pw942]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt239 pt237 pt240 pt241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw943 := cornerPower qLo qHi (10263123/8388608:ℚ) (13766587028626,13766587028658) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (222637/8388608:ℚ) (31765258680,31765258685) (by decide +kernel)

private def pw945 := cornerPower qLo qHi (6514093/8388608:ℚ) (6697521938289,6697521938310) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw943,pw944,pw944,pw945]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt237 pt238 pt241 pt242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def pw946 := cornerPower qLo qHi (10945639/8388608:ℚ) (15245594032659,15245594032706) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (1637273/8388608:ℚ) (750516180823,750516180839) (by decide +kernel)

private def pw948 := cornerPower qLo qHi (5831577/8388608:ℚ) (5619895786071,5619895786096) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw946,pw947,pw947,pw948]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt220 pt221 pt242 pt243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw949 := cornerPower qLo qHi (11628155/8388608:ℚ) (16779569997203,16779569997265) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (3051909/8388608:ℚ) (2013788836015,2013788836040) (by decide +kernel)

private def pw951 := cornerPower qLo qHi (5149061/8388608:ℚ) (4613689836198,4613689836225) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw949,pw950,pw950,pw951]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt221 pt235 pt243 pt244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw952 := cornerPower qLo qHi (12310671/8388608:ℚ) (18367150947285,18367150947363) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (4466545/8388608:ℚ) (3682705061542,3682705061570) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw952,pw953,pw953,pw953]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt235 pt236 pt244 pt245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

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
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox00Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)], ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)], ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)], ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)], ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)], ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)], ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)], ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaCompactBox00Chart1.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox00Chart1.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

