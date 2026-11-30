-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g1_rational480pack1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:54:01.634127+00:00
-- url     : https://prove2.me/submissions/51a6e373-7669-481d-addb-6ed2270a1e71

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

namespace HlawkaHighG1RationalPack480Bin1P0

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

private def box_11000000000 : RayRectangle := ⟨⟨(0:ℚ),(1/32:ℚ)⟩,⟨(0:ℚ),(1/16:ℚ)⟩⟩

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def pw0 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (8154437/8388608:ℚ) (9561178589334,9561178589340) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (234171/8388608:ℚ) (34412780790,34412780794) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (16419829/16777216:ℚ) (9664482279555,9664482279560) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (619531/16777216:ℚ) (53615777814,53615777819) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (357387/16777216:ℚ) (22418500889,22418500893) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (16157685/16777216:ℚ) (9421076061112,9421076061119) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw7]⟩

private def pw8 := cornerPower qLo qHi (16442551/16777216:ℚ) (9685687911448,9685687911453) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (334665/16777216:ℚ) (20201798537,20201798541) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (596809/16777216:ℚ) (50532681974,50532681979) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (16180407/16777216:ℚ) (9442083130822,9442083130829) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw8,pw9,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (33130045/33554432:ℚ) (9800281264461,9800281264465) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (948675/33554432:ℚ) (35113624626,35113624630) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (32081469/33554432:ℚ) (9313225813594,9313225813601) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw12,pw13,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw16 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_11000000000000 : Fin 3 → ℚ := ![(-2605/131072:ℚ), (20117/131072:ℚ), (-3960133/4194304:ℚ)]

private def mixed_11000000000000 : ℚ := (-23033/4096:ℚ)

private def form_11000000000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000 mixed_11000000000000

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000) (cross:=mixed_11000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000) (ps:=profiles) box_11000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw17,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def pw18 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (33094855/33554432:ℚ) (9783787499149,9783787499154) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1508153/33554432:ℚ) (73210421532,73210421538) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (459577/33554432:ℚ) (11132537857,11132537861) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (32046279/33554432:ℚ) (9297039618491,9297039618499) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw19,pw20,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (32988429/33554432:ℚ) (9733967420746,9733967420751) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1090291/33554432:ℚ) (43777098693,43777098698) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (828147/33554432:ℚ) (28310464069,28310464074) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (32201997/33554432:ℚ) (9368743266941,9368743266948) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (8331551/8388608:ℚ) (9892409884954,9892409884957) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (319201/8388608:ℚ) (56227214433,56227214438) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (122593/8388608:ℚ) (12337819694,12337819697) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (8003871/8388608:ℚ) (9282883500443,9282883500451) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw18,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_110000000000010 : Fin 3 → ℚ := ![(64879/131072:ℚ), (6947/262144:ℚ), (-15807245/16777216:ℚ)]

private def mixed_110000000000010 : ℚ := (-41289/1024:ℚ)

private def form_110000000000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000010 mixed_110000000000010

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000010) (cross:=mixed_110000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000010) (ps:=profiles) box_110000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def pw35 := cornerPower qLo qHi (8371183/8388608:ℚ) (9967096820480,9967096820483) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (279569/8388608:ℚ) (45571359800,45571359804) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (148497/8388608:ℚ) (16718208162,16718208166) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7977967/8388608:ℚ) (9235310870400,9235310870408) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw18,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw39.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011 : Fin 3 → ℚ := ![(199/4096:ℚ), (-58719/262144:ℚ), (-7874367/8388608:ℚ)]

private def mixed_110000000000011 : ℚ := (-1057/128:ℚ)

private def form_110000000000011 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011 mixed_110000000000011

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011) (cross:=mixed_110000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011) (ps:=profiles) box_110000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def pw40 := cornerPower qLo qHi (515803/524288:ℚ) (9744708904457,9744708904461) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (12581/524288:ℚ) (27076402179,27076402183) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (16677/524288:ℚ) (42324784059,42324784063) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (503515/524288:ℚ) (9379334260671,9379334260678) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (33120517/33554432:ℚ) (9795814421133,9795814421137) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (433915/33554432:ℚ) (10163507804,10163507808) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1482491/33554432:ℚ) (71245862447,71245862452) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (32071941/33554432:ℚ) (9308842233978,9308842233986) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw18,pw0,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (16639089/16777216:ℚ) (9869824445984,9869824445988) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (269199/16777216:ℚ) (14307134793,14307134797) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (662415/16777216:ℚ) (59616009076,59616009081) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (15983729/16777216:ℚ) (9260822377771,9260822377779) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw18,pw15,![pw48,pw49,pw50,pw51]⟩

private def shift_110000000000100 : Fin 3 → ℚ := ![(26729/262144:ℚ), (36153/131072:ℚ), (-15872471/16777216:ℚ)]

private def mixed_110000000000100 : ℚ := (-31371/2048:ℚ)

private def form_110000000000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100 mixed_110000000000100

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100) (cross:=mixed_110000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100) (ps:=profiles) box_110000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def pw52 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (4142669/4194304:ℚ) (9805583099922,9805583099926) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (84403/4194304:ℚ) (20484478234,20484478238) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (149939/4194304:ℚ) (50928743324,50928743329) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (4011597/4194304:ℚ) (9318428852040,9318428852047) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (16653043/16777216:ℚ) (9882946568643,9882946568647) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (386317/16777216:ℚ) (25362165650,25362165654) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (517389/16777216:ℚ) (40297292771,40297292776) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (15997683/16777216:ℚ) (9273639780264,9273639780271) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw32.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001010 : Fin 3 → ℚ := ![(47193/131072:ℚ), (104581/131072:ℚ), (-15947765/16777216:ℚ)]

private def mixed_1100000000001010 : ℚ := (-46081/1024:ℚ)

private def form_1100000000001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010 mixed_1100000000001010

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010) (cross:=mixed_1100000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010) (ps:=profiles) box_1100000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt3 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private def box_11000000000010110 : RayRectangle := box_1100000000001011.half true false

private def pw61 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (33205439/33554432:ℚ) (9835653391001,9835653391005) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (742209/33554432:ℚ) (23797566237,23797566241) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1135425/33554432:ℚ) (46683962865,46683962870) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (32025791/33554432:ℚ) (9287620626981,9287620626989) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw52,pw61,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (16707431/16777216:ℚ) (9934153575348,9934153575352) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (266393/16777216:ℚ) (14071489964,14071489968) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (594073/16777216:ℚ) (50166000485,50166000490) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (15986535/16777216:ℚ) (9263399294610,9263399294617) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw18,pw61,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw70.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw39.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010110 : Fin 3 → ℚ := ![(8715/8192:ℚ), (27405/8192:ℚ), (-8130533/8388608:ℚ)]

private def mixed_11000000000010110 : ℚ := (-72597/512:ℚ)

private def form_11000000000010110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010110 mixed_11000000000010110

private theorem check_11000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010110) (cross:=mixed_11000000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010110) (ps:=profiles) box_11000000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11000000000010111 : RayRectangle := box_1100000000001011.half true true

private def pw72 := cornerPower qLo qHi (16765073/16777216:ℚ) (9988530799760,9988530799763) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (274287/16777216:ℚ) (14738091167,14738091170) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (536431/16777216:ℚ) (42673131502,42673131507) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (15978641/16777216:ℚ) (9256150439424,9256150439432) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw18,pw3,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw76.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010111 : Fin 3 → ℚ := ![(-4305/16384:ℚ), (275/2048:ℚ), (-7814873/8388608:ℚ)]

private def mixed_11000000000010111 : ℚ := (-14637/512:ℚ)

private def form_11000000000010111 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010111 mixed_11000000000010111

private theorem check_11000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010111) (cross:=mixed_11000000000010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010111) (ps:=profiles) box_11000000000010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_split box_1100000000001011 true check_11000000000010110 check_11000000000010111

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def box_1100000000001100 : RayRectangle := box_110000000000110.half true false

private def pw77 := cornerPower qLo qHi (1041529/1048576:ℚ) (9893691485640,9893691485644) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31623/1048576:ℚ) (38896544544,38896544549) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (23431/1048576:ℚ) (24184075927,24184075931) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1000569/1048576:ℚ) (9284135371880,9284135371887) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw52,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (33521241/33554432:ℚ) (9984326580607,9984326580610) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (819623/33554432:ℚ) (27850005339,27850005343) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31948377/33554432:ℚ) (9252062748162,9252062748170) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw52,pw52,![pw81,pw82,pw82,pw83]⟩

private def shift_1100000000001100 : Fin 3 → ℚ := ![(-12425/131072:ℚ), (-35267/131072:ℚ), (-15668069/16777216:ℚ)]

private def mixed_1100000000001100 : ℚ := (-1017/64:ℚ)

private def form_1100000000001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001100 mixed_1100000000001100

private theorem check_1100000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001100) (cross:=mixed_1100000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001100) (ps:=profiles) box_1100000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1100000000001101 : RayRectangle := box_110000000000110.half true true

private def box_11000000000011010 : RayRectangle := box_1100000000001101.half false false

private def box_110000000000110100 : RayRectangle := box_11000000000011010.half true false

private def pw84 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8358235/8388608:ℚ) (9942673373040,9942673373044) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (259749/8388608:ℚ) (40557950992,40557950997) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (161445/8388608:ℚ) (19086875214,19086875218) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (7997787/8388608:ℚ) (9271702145308,9271702145316) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw84,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (33451233/33554432:ℚ) (9951297239445,9951297239448) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (889631/33554432:ℚ) (31713432100,31713432104) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (758559/33554432:ℚ) (24633792613,24633792617) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (32009441/33554432:ℚ) (9280106535245,9280106535253) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw89,pw52,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (16753547/16777216:ℚ) (9977648857290,9977648857293) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (482421/16777216:ℚ) (36066773841,36066773845) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (351349/16777216:ℚ) (21821158284,21821158288) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (15967115/16777216:ℚ) (9245570174882,9245570174890) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw89,pw84,![pw94,pw95,pw96,pw97]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw32.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw70.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110100 : Fin 3 → ℚ := ![(-345675/65536:ℚ), (-28885/8192:ℚ), (-3570699/4194304:ℚ)]

private def mixed_110000000000110100 : ℚ := (48151/256:ℚ)

private def form_110000000000110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110100 mixed_110000000000110100

private theorem check_110000000000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110100) (cross:=mixed_110000000000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110100) (ps:=profiles) box_110000000000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_110000000000110101 : RayRectangle := box_11000000000011010.half true true

private def box_1100000000001101010 : RayRectangle := box_110000000000110101.half false false

private def pw98 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (33470275/33554432:ℚ) (9960277137705,9960277137708) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1001661/33554432:ℚ) (38272428585,38272428589) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (673981/33554432:ℚ) (20424742638,20424742642) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (31962947/33554432:ℚ) (9258751209689,9258751209697) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw98,pw84,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (16761541/16777216:ℚ) (9985195698009,9985195698012) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (539963/16777216:ℚ) (43119316663,43119316668) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (310587/16777216:ℚ) (17947105791,17947105795) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (15942341/16777216:ℚ) (9222844059909,9222844059917) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw98,pw18,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw32.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw108.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001101010 : Fin 3 → ℚ := ![(1269/16384:ℚ), (2733/8192:ℚ), (-4012835/4194304:ℚ)]

private def mixed_1100000000001101010 : ℚ := (-1015/128:ℚ)

private def form_1100000000001101010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001101010 mixed_1100000000001101010

private theorem check_1100000000001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001101010) (cross:=mixed_1100000000001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001101010) (ps:=profiles) box_1100000000001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt7 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1100000000001101011 : RayRectangle := box_110000000000110101.half false true

private def box_11000000000011010110 : RayRectangle := box_1100000000001101011.half true false

private def pw109 := cornerPower qLo qHi (15/512:ℚ) (37150892412,37150892417) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16748465/16777216:ℚ) (9972852223469,9972852223472) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (520271/16777216:ℚ) (40653643853,40653643858) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (323663/16777216:ℚ) (19159349277,19159349281) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (15962033/16777216:ℚ) (9240906583771,9240906583779) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw98,pw109,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (33534259/33554432:ℚ) (9990472845483,9990472845486) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1003213/33554432:ℚ) (38366459939,38366459944) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (675533/33554432:ℚ) (20499338022,20499338026) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31895859/33554432:ℚ) (9227968796419,9227968796427) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw89,pw109,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (512/9:ℚ) (53505965434068,53505965436376) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (5/256:ℚ) pw118.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (15/512:ℚ) pw108.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011010110 : Fin 3 → ℚ := ![(3089/32768:ℚ), (10703/32768:ℚ), (-8026389/8388608:ℚ)]

private def mixed_11000000000011010110 : ℚ := (-255/32:ℚ)

private def form_11000000000011010110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011010110 mixed_11000000000011010110

private theorem check_11000000000011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011010110) (cross:=mixed_11000000000011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011010110) (ps:=profiles) box_11000000000011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11000000000011010111 : RayRectangle := box_1100000000001101011.half true true

private theorem check_11000000000011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011010111) (main:=2) ![(1631/1048576:ℚ), (1847/524288:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101011 :=
  adaptiveCornerCheck_split box_1100000000001101011 true check_11000000000011010110 check_11000000000011010111

private theorem check_110000000000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110101 :=
  adaptiveCornerCheck_split box_110000000000110101 false check_1100000000001101010 check_1100000000001101011

private theorem check_11000000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011010 :=
  adaptiveCornerCheck_split box_11000000000011010 true check_110000000000110100 check_110000000000110101

private def box_11000000000011011 : RayRectangle := box_1100000000001101.half false true

private def box_110000000000110110 : RayRectangle := box_11000000000011011.half true false

private def box_1100000000001101100 : RayRectangle := box_110000000000110110.half false false

private def pw119 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (8371625/8388608:ℚ) (9967930942927,9967930942930) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (213591/8388608:ℚ) (29744060798,29744060802) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (197207/8388608:ℚ) (26209846236,26209846240) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (7994793/8388608:ℚ) (9266201509791,9266201509799) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw119,pw52,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (33543397/33554432:ℚ) (9994788056972,9994788056975) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (928539/33554432:ℚ) (33939706370,33939706374) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (731931/33554432:ℚ) (23277369091,23277369095) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (31904997/33554432:ℚ) (9232159417065,9232159417072) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw119,pw84,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw128.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001101100 : Fin 3 → ℚ := ![(3717/32768:ℚ), (20035/65536:ℚ), (-16048341/16777216:ℚ)]

private def mixed_1100000000001101100 : ℚ := (-259/32:ℚ)

private def form_1100000000001101100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001101100 mixed_1100000000001101100

private theorem check_1100000000001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001101100) (cross:=mixed_1100000000001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001101100) (ps:=profiles) box_1100000000001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1100000000001101101 : RayRectangle := box_110000000000110110.half false true

private def box_11000000000011011010 : RayRectangle := box_1100000000001101101.half true false

private def pw129 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (33515207/33554432:ℚ) (9981478186222,9981478186225) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (891193/33554432:ℚ) (31801731199,31801731203) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (760121/33554432:ℚ) (24714238407,24714238411) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (31942343/33554432:ℚ) (9249293320189,9249293320197) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw119,pw129,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (4193809/4194304:ℚ) (9998129536255,9998129536258) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (106991/4194304:ℚ) (29830407443,29830407447) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (98799/4194304:ℚ) (26292258074,26292258078) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (3989009/4194304:ℚ) (9235404443122,9235404443130) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw52,pw129,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (512/11:ℚ) (49230201534901,49230201536920) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (3/128:ℚ) pw138.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw70.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011011010 : Fin 3 → ℚ := ![(4315/32768:ℚ), (9825/32768:ℚ), (-16051817/16777216:ℚ)]

private def mixed_11000000000011011010 : ℚ := (-131/16:ℚ)

private def form_11000000000011011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011011010 mixed_11000000000011011010

private theorem check_11000000000011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011011010) (cross:=mixed_11000000000011011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011011010) (ps:=profiles) box_11000000000011011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt17 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11000000000011011011 : RayRectangle := box_1100000000001101101.half true true

private def box_110000000000110110110 : RayRectangle := box_11000000000011011011.half false false

private def box_1100000000001101101100 : RayRectangle := box_110000000000110110110.half true false

private def pw139 := cornerPower qLo qHi (27/1024:ℚ) (31437307556,31437307560) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16764683/16777216:ℚ) (9988162520885,9988162520888) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (454901/16777216:ℚ) (32860638063,32860638067) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (372981/16777216:ℚ) (23988571466,23988571470) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (15961867/16777216:ℚ) (9240754265453,9240754265461) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw119,pw139,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (23/1024:ℚ) (24382319006,24382319010) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33532905/33554432:ℚ) (9989833508457,9989833508460) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (873495/33554432:ℚ) (30806588679,30806588684) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (775191/33554432:ℚ) (25495328236,25495328240) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (31927273/33554432:ℚ) (9242377971370,9242377971378) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw144,pw129,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (16773597/16777216:ℚ) (9996581305627,9996581305630) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (445987/16777216:ℚ) (31845914719,31845914723) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (380451/16777216:ℚ) (24754497594,24754497598) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (15954397/16777216:ℚ) (9233900900276,9233900900284) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw144,pw139,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (23/1024:ℚ) pw138.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((23/1024:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (512/13:ℚ) (45932529876748,45932529878550) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (13/512:ℚ) (27/1024:ℚ) pw154.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((13/512:ℚ):ℝ) ((27/1024:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(13/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001101101100 : Fin 3 → ℚ := ![(1033/8192:ℚ), (5085/16384:ℚ), (-16054861/16777216:ℚ)]

private def mixed_1100000000001101101100 : ℚ := (-65/8:ℚ)

private def form_1100000000001101101100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001101101100 mixed_1100000000001101101100

private theorem check_1100000000001101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001101101100) (cross:=mixed_1100000000001101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001101101100) (ps:=profiles) box_1100000000001101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1100000000001101101101 : RayRectangle := box_110000000000110110110.half true true

private theorem check_1100000000001101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001101101101) (main:=2) ![(2249/1048576:ℚ), (3121/1048576:ℚ), (1:ℚ)] ![(2573/1048576:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000110110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110110110 :=
  adaptiveCornerCheck_split box_110000000000110110110 true check_1100000000001101101100 check_1100000000001101101101

private def box_110000000000110110111 : RayRectangle := box_11000000000011011011.half false true

private theorem check_110000000000110110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000110110111) (main:=2) ![(1207/524288:ℚ), (1469/524288:ℚ), (1:ℚ)] ![(43/16384:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011011011 :=
  adaptiveCornerCheck_split box_11000000000011011011 false check_110000000000110110110 check_110000000000110110111

private theorem check_1100000000001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101101 :=
  adaptiveCornerCheck_split box_1100000000001101101 true check_11000000000011011010 check_11000000000011011011

private theorem check_110000000000110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110110 :=
  adaptiveCornerCheck_split box_110000000000110110 false check_1100000000001101100 check_1100000000001101101

private def box_110000000000110111 : RayRectangle := box_11000000000011011.half true true

private theorem check_110000000000110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110111) (main:=2) ![⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9207176050528,9207176050536),
    (9676371313717,9676371313726),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011011 :=
  adaptiveCornerCheck_split box_11000000000011011 true check_110000000000110110 check_110000000000110111

private theorem check_1100000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101 :=
  adaptiveCornerCheck_split box_1100000000001101 false check_11000000000011010 check_11000000000011011

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_split box_110000000000110 true check_1100000000001100 check_1100000000001101

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private def box_1100000000001110 : RayRectangle := box_110000000000111.half true false

private def box_11000000000011100 : RayRectangle := box_1100000000001110.half false false

private def box_110000000000111000 : RayRectangle := box_11000000000011100.half true false

private def pw155 := cornerPower qLo qHi (8360019/8388608:ℚ) (9946037168244,9946037168248) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (192429/8388608:ℚ) (25210517696,25210517700) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (225197/8388608:ℚ) (32346116491,32346116496) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (7999571/8388608:ℚ) (9274980317874,9274980317882) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw52,pw89,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (16713977/16777216:ℚ) (9940323302355,9940323302359) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (325383/16777216:ℚ) (19320974502,19320974506) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (521991/16777216:ℚ) (40866868222,40866868227) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (15993081/16777216:ℚ) (9269411904684,9269411904692) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw84,pw3,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (33530127/33554432:ℚ) (9988521828805,9988521828808) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (679665/33554432:ℚ) (20698427441,20698427445) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (941809/33554432:ℚ) (34711685973,34711685977) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (31957263/33554432:ℚ) (9256141717082,9256141717090) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw84,pw89,![pw163,pw164,pw165,pw166]⟩

private def shift_110000000000111000 : Fin 3 → ℚ := ![(-11475/4096:ℚ), (-64839/16384:ℚ), (-7249047/8388608:ℚ)]

private def mixed_110000000000111000 : ℚ := (31817/256:ℚ)

private def form_110000000000111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111000 mixed_110000000000111000

private theorem check_110000000000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111000) (cross:=mixed_110000000000111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111000) (ps:=profiles) box_110000000000111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_110000000000111001 : RayRectangle := box_11000000000011100.half true true

private def box_1100000000001110010 : RayRectangle := box_110000000000111001.half false false

private def box_11000000000011100100 : RayRectangle := box_1100000000001110010.half true false

private def pw167 := cornerPower qLo qHi (33492281/33554432:ℚ) (9970658533317,9970658533320) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (783047/33554432:ℚ) (25906057778,25906057782) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (848583/33554432:ℚ) (29425701068,29425701072) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (31984953/33554432:ℚ) (9268856601019,9268856601026) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw52,pw119,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (33496729/33554432:ℚ) (9972757375363,9972757375366) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (713063/33554432:ℚ) (22333504094,22333504098) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (909671/33554432:ℚ) (32853139102,32853139106) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (31989401/33554432:ℚ) (9270899664590,9270899664598) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw129,pw89,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (33526761/33554432:ℚ) (9986932600191,9986932600194) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (748567/33554432:ℚ) (24121481431,24121481435) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (879639/33554432:ℚ) (31150736527,31150736531) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (31953897/33554432:ℚ) (9254596533297,9254596533305) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw129,pw119,![pw175,pw176,pw177,pw178]⟩

private def shift_11000000000011100100 : Fin 3 → ℚ := ![(-245615/32768:ℚ), (-285513/32768:ℚ), (-6400107/8388608:ℚ)]

private def mixed_11000000000011100100 : ℚ := (22173/64:ℚ)

private def form_11000000000011100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011100100 mixed_11000000000011100100

private theorem check_11000000000011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011100100) (cross:=mixed_11000000000011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011100100) (ps:=profiles) box_11000000000011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11000000000011100101 : RayRectangle := box_1100000000001110010.half true true

private def box_110000000000111001010 : RayRectangle := box_11000000000011100101.half false false

private def pw179 := cornerPower qLo qHi (25/1024:ℚ) (27827227897,27827227901) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (33509587/33554432:ℚ) (9978825493400,9978825493403) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (765741/33554432:ℚ) (25004478223,25004478227) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (864045/33554432:ℚ) (30280019392,30280019396) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (31969491/33554432:ℚ) (9261755859667,9261755859674) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw179,pw119,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (33538813/33554432:ℚ) (9992623281852,9992623281855) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (802051/33554432:ℚ) (26909608186,26909608190) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (834819/33554432:ℚ) (28672820199,28672820203) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (31933181/33554432:ℚ) (9245088817587,9245088817595) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw179,pw52,![pw184,pw185,pw186,pw187]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (25/1024:ℚ) pw70.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((25/1024:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111001010 : Fin 3 → ℚ := ![(501/4096:ℚ), (637/2048:ℚ), (-16051385/16777216:ℚ)]

private def mixed_110000000000111001010 : ℚ := (-133/16:ℚ)

private def form_110000000000111001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111001010 mixed_110000000000111001010

private theorem check_110000000000111001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111001010) (cross:=mixed_110000000000111001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111001010) (ps:=profiles) box_110000000000111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt17 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap19Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110000000000111001011 : RayRectangle := box_11000000000011100101.half false true

private def box_1100000000001110010110 : RayRectangle := box_110000000000111001011.half true false

private def pw188 := cornerPower qLo qHi (33524267/33554432:ℚ) (9985755139243,9985755139247) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (783829/33554432:ℚ) (25947074983,25947074987) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (849365/33554432:ℚ) (29468691842,29468691846) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (31951403/33554432:ℚ) (9253451708085,9253451708093) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw179,pw144,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (16770787/16777216:ℚ) (9993927132003,9993927132006) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (383261/16777216:ℚ) (25044911174,25044911178) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (432413/16777216:ℚ) (30323410886,30323410890) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (15967971/16777216:ℚ) (9246355784536,9246355784544) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw129,pw144,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower (2-qHi) (2-qLo) (1024/25:ℚ) (46686341313478,46686341315329) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (25/1024:ℚ) (13/512:ℚ) pw196.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((25/1024:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(25/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110010110 : Fin 3 → ℚ := ![(267/2048:ℚ), (5029/16384:ℚ), (-16053211/16777216:ℚ)]

private def mixed_1100000000001110010110 : ℚ := (-133/16:ℚ)

private def form_1100000000001110010110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110010110 mixed_1100000000001110010110

private theorem check_1100000000001110010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110010110) (cross:=mixed_1100000000001110010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110010110) (ps:=profiles) box_1100000000001110010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt37 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000001110010111 : RayRectangle := box_110000000000111001011.half true true

private def box_11000000000011100101110 : RayRectangle := box_1100000000001110010111.half false false

private def pw197 := cornerPower qLo qHi (51/2048:ℚ) (28714475942,28714475946) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (33532937/33554432:ℚ) (9989848618168,9989848618171) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (775159/33554432:ℚ) (25493660161,25493660165) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (857079/33554432:ℚ) (29894011822,29894011826) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (31943689/33554432:ℚ) (9249911067960,9249911067968) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw197,pw144,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (16773775/16777216:ℚ) (9996749443535,9996749443538) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (396657/16777216:ℚ) (26446482674,26446482678) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (421233/16777216:ℚ) (29090216586,29090216591) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15962767/16777216:ℚ) (9241580098764,9241580098772) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw197,pw52,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (25/1024:ℚ) (51/2048:ℚ) pw196.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((25/1024:ℚ):ℝ) ((51/2048:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(25/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw207 := cornerPower (2-qHi) (2-qLo) (1024/23:ℚ) (48330273223334,48330273225293) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (23/1024:ℚ) (3/128:ℚ) pw207.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((23/1024:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw207 (B:=(23/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011100101110 : Fin 3 → ℚ := ![(1063/8192:ℚ), (1297/4096:ℚ), (-16056043/16777216:ℚ)]

private def mixed_11000000000011100101110 : ℚ := (-67/8:ℚ)

private def form_11000000000011100101110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011100101110 mixed_11000000000011100101110

private theorem check_11000000000011100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011100101110) (cross:=mixed_11000000000011100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011100101110) (ps:=profiles) box_11000000000011100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11000000000011100101111 : RayRectangle := box_1100000000001110010111.half false true

private def box_110000000000111001011110 : RayRectangle := box_11000000000011100101111.half true false

private def pw208 := cornerPower qLo qHi (47/2048:ℚ) (25227754753,25227754757) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (8385065/8388608:ℚ) (9993306602950,9993306602953) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (196055/8388608:ℚ) (25967592565,25967592569) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (212439/8388608:ℚ) (29490195914,29490195918) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (7983657/8388608:ℚ) (9245752808573,9245752808581) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw197,pw208,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (16774465/16777216:ℚ) (9997401223942,9997401223945) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (387775/16777216:ℚ) (25514044715,25514044719) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (428735/16777216:ℚ) (29915629898,29915629902) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (15963457/16777216:ℚ) (9242213256081,9242213256089) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw129,pw208,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (2048/51:ℚ) (46304206576791,46304206578617) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (51/2048:ℚ) (13/512:ℚ) pw217.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((51/2048:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw217 (B:=(51/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (23/1024:ℚ) (47/2048:ℚ) pw207.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((23/1024:ℚ):ℝ) ((47/2048:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw207 (B:=(23/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111001011110 : Fin 3 → ℚ := ![(1073/8192:ℚ), (319/1024:ℚ), (-8027897/8388608:ℚ)]

private def mixed_110000000000111001011110 : ℚ := (-33/4:ℚ)

private def form_110000000000111001011110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111001011110 mixed_110000000000111001011110

private theorem check_110000000000111001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111001011110) (cross:=mixed_110000000000111001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111001011110) (ps:=profiles) box_110000000000111001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110000000000111001011111 : RayRectangle := box_11000000000011100101111.half true true

private theorem check_110000000000111001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111001011111) (main:=2) ![(89/32768:ℚ), (2499/1048576:ℚ), (1:ℚ)] ![(781/262144:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100101111 :=
  adaptiveCornerCheck_split box_11000000000011100101111 true check_110000000000111001011110 check_110000000000111001011111

private theorem check_1100000000001110010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110010111 :=
  adaptiveCornerCheck_split box_1100000000001110010111 false check_11000000000011100101110 check_11000000000011100101111

private theorem check_110000000000111001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001011 :=
  adaptiveCornerCheck_split box_110000000000111001011 true check_1100000000001110010110 check_1100000000001110010111

private theorem check_11000000000011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100101 :=
  adaptiveCornerCheck_split box_11000000000011100101 false check_110000000000111001010 check_110000000000111001011

private theorem check_1100000000001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110010 :=
  adaptiveCornerCheck_split box_1100000000001110010 true check_11000000000011100100 check_11000000000011100101

private def box_1100000000001110011 : RayRectangle := box_110000000000111001.half false true

private def box_11000000000011100110 : RayRectangle := box_1100000000001110011.half true false

private def box_110000000000111001100 : RayRectangle := box_11000000000011100110.half false false

private def pw218 := cornerPower qLo qHi (4189187/4194304:ℚ) (9980670550588,9980670550591) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (87037/4194304:ℚ) (21506902358,21506902362) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (115709/4194304:ℚ) (33773762173,33773762178) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (3996675/4194304:ℚ) (9263550832169,9263550832177) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw139,pw89,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (4192975/4194304:ℚ) (9994978380338,9994978380342) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (91441/4194304:ℚ) (23257058721,23257058725) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (111921/4194304:ℚ) (32038186330,32038186335) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (3992271/4194304:ℚ) (9247377297481,9247377297489) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw139,pw119,![pw222,pw223,pw224,pw225]⟩

private def shift_110000000000111001100 : Fin 3 → ℚ := ![(2337/16384:ℚ), (613/2048:ℚ), (-16053971/16777216:ℚ)]

private def mixed_110000000000111001100 : ℚ := (-17/2:ℚ)

private def form_110000000000111001100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111001100 mixed_110000000000111001100

private theorem check_110000000000111001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111001100) (cross:=mixed_110000000000111001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111001100) (ps:=profiles) box_110000000000111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_110000000000111001101 : RayRectangle := box_11000000000011100110.half false true

private def box_1100000000001110011010 : RayRectangle := box_110000000000111001101.half true false

private def pw226 := cornerPower qLo qHi (21/1024:ℚ) (21108406672,21108406676) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (33528717/33554432:ℚ) (9987856097795,9987856097798) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (713843/33554432:ℚ) (22372237123,22372237127) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (910451/33554432:ℚ) (32897798720,32897798724) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (31955853/33554432:ℚ) (9255494435994,9255494436002) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw139,pw226,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (33545485/33554432:ℚ) (9995774163740,9995774163743) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (697075/33554432:ℚ) (21545051298,21545051302) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (926451/33554432:ℚ) (33818821597,33818821601) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (31939853/33554432:ℚ) (9248150572846,9248150572854) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw84,pw226,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower (2-qHi) (2-qLo) (1024/27:ℚ) (45218664210202,45218664211958) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (27/1024:ℚ) (7/256:ℚ) pw235.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((27/1024:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(27/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (21/1024:ℚ) pw128.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((21/1024:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110011010 : Fin 3 → ℚ := ![(2493/16384:ℚ), (2431/8192:ℚ), (-16056803/16777216:ℚ)]

private def mixed_1100000000001110011010 : ℚ := (-137/16:ℚ)

private def form_1100000000001110011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110011010 mixed_1100000000001110011010

private theorem check_1100000000001110011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110011010) (cross:=mixed_1100000000001110011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110011010) (ps:=profiles) box_1100000000001110011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt34 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1100000000001110011011 : RayRectangle := box_110000000000111001101.half true true

private def box_11000000000011100110110 : RayRectangle := box_1100000000001110011011.half false false

private def pw236 := cornerPower qLo qHi (55/2048:ℚ) (32365013952,32365013956) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (16768559/16777216:ℚ) (9991822868912,9991822868915) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (352721/16777216:ℚ) (21956367921,21956367925) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (459217/16777216:ℚ) (33356158365,33356158369) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (15973935/16777216:ℚ) (9251830038345,9251830038353) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw236,pw226,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (16776135/16777216:ℚ) (9998978786363,9998978786366) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (361529/16777216:ℚ) (22831704613,22831704617) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (451641/16777216:ℚ) (32488174723,32488174727) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (15965127/16777216:ℚ) (9243745746575,9243745746583) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw236,pw119,![pw241,pw242,pw243,pw244]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (27/1024:ℚ) (55/2048:ℚ) pw235.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((27/1024:ℚ):ℝ) ((55/2048:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(27/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw245 := cornerPower (2-qHi) (2-qLo) (1024/21:ℚ) (50189951556235,50189951558318) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (21/1024:ℚ) (11/512:ℚ) pw245.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((21/1024:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(21/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011100110110 : Fin 3 → ℚ := ![(155/1024:ℚ), (5027/16384:ℚ), (-8029675/8388608:ℚ)]

private def mixed_11000000000011100110110 : ℚ := (-69/8:ℚ)

private def form_11000000000011100110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011100110110 mixed_11000000000011100110110

private theorem check_11000000000011100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011100110110) (cross:=mixed_11000000000011100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011100110110) (ps:=profiles) box_11000000000011100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_11000000000011100110111 : RayRectangle := box_1100000000001110011011.half false true

private def box_110000000000111001101110 : RayRectangle := box_11000000000011100110111.half true false

private def pw246 := cornerPower qLo qHi (43/2048:ℚ) (21910507968,21910507972) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (33544711/33554432:ℚ) (9995408619974,9995408619977) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (714233/33554432:ℚ) (22391612925,22391612929) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (910841/33554432:ℚ) (32920136925,32920136929) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (31939079/33554432:ℚ) (9247795368024,9247795368032) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw236,pw246,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (4194139/4194304:ℚ) (9999376497735,9999376497738) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (88229/4194304:ℚ) (21975610045,21975610049) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (114853/4194304:ℚ) (33378610912,33378610916) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3991387/4194304:ℚ) (9244132095805,9244132095812) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw84,pw246,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower (2-qHi) (2-qLo) (2048/55:ℚ) (44875605779674,44875605781408) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (55/2048:ℚ) (7/256:ℚ) pw255.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((55/2048:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw255 (B:=(55/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (21/1024:ℚ) (43/2048:ℚ) pw245.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((21/1024:ℚ):ℝ) ((43/2048:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(21/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111001101110 : Fin 3 → ℚ := ![(1253/8192:ℚ), (2469/8192:ℚ), (-16059351/16777216:ℚ)]

private def mixed_110000000000111001101110 : ℚ := (-17/2:ℚ)

private def form_110000000000111001101110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111001101110 mixed_110000000000111001101110

private theorem check_110000000000111001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111001101110) (cross:=mixed_110000000000111001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111001101110) (ps:=profiles) box_110000000000111001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_110000000000111001101111 : RayRectangle := box_11000000000011100110111.half true true

private theorem check_110000000000111001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111001101111) (main:=2) ![(1607/524288:ℚ), (2167/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (1199/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100110111 :=
  adaptiveCornerCheck_split box_11000000000011100110111 true check_110000000000111001101110 check_110000000000111001101111

private theorem check_1100000000001110011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110011011 :=
  adaptiveCornerCheck_split box_1100000000001110011011 false check_11000000000011100110110 check_11000000000011100110111

private theorem check_110000000000111001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001101 :=
  adaptiveCornerCheck_split box_110000000000111001101 true check_1100000000001110011010 check_1100000000001110011011

private theorem check_11000000000011100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100110 :=
  adaptiveCornerCheck_split box_11000000000011100110 false check_110000000000111001100 check_110000000000111001101

private def box_11000000000011100111 : RayRectangle := box_1100000000001110011.half true true

private def box_110000000000111001110 : RayRectangle := box_11000000000011100111.half false false

private def box_1100000000001110011100 : RayRectangle := box_110000000000111001110.half true false

private def box_11000000000011100111000 : RayRectangle := box_1100000000001110011100.half false false

private def pw256 := cornerPower qLo qHi (53/2048:ℚ) (30519596835,30519596839) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33535297/33554432:ℚ) (9990962982616,9990962982619) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (740031/33554432:ℚ) (23686977694,23686977698) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (887487/33554432:ℚ) (31592380432,31592380437) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (31946049/33554432:ℚ) (9250994228593,9250994228600) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw256,pw119,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (16775089/16777216:ℚ) (9997990673642,9997990673645) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (378959/16777216:ℚ) (24600807986,24600807990) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (436303/16777216:ℚ) (30756909476,30756909480) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (15964081/16777216:ℚ) (9242785864310,9242785864318) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw256,pw144,![pw261,pw262,pw263,pw264]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (13/512:ℚ) (53/2048:ℚ) pw154.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((13/512:ℚ):ℝ) ((53/2048:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(13/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011100111000 : Fin 3 → ℚ := ![(9/64:ℚ), (5107/16384:ℚ), (-16057579/16777216:ℚ)]

private def mixed_11000000000011100111000 : ℚ := (-17/2:ℚ)

private def form_11000000000011100111000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011100111000 mixed_11000000000011100111000

private theorem check_11000000000011100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011100111000) (cross:=mixed_11000000000011100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011100111000) (ps:=profiles) box_11000000000011100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt41 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap31Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11000000000011100111001 : RayRectangle := box_1100000000001110011100.half false true

private def box_110000000000111001110010 : RayRectangle := box_11000000000011100111001.half true false

private def pw265 := cornerPower qLo qHi (45/2048:ℚ) (23547566829,23547566833) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (16771377/16777216:ℚ) (9994484392435,9994484392438) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (374479/16777216:ℚ) (24141454067,24141454071) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (440015/16777216:ℚ) (31172685593,31172685598) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (15968561/16777216:ℚ) (9246897282168,9246897282176) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw256,pw265,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (33551291/33554432:ℚ) (9998516371573,9998516371576) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (740421/33554432:ℚ) (23706766075,23706766079) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (887877/33554432:ℚ) (31614387378,31614387382) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (31929275/33554432:ℚ) (9243296542790,9243296542798) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw139,pw265,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower (2-qHi) (2-qLo) (2048/53:ℚ) (45570832000883,45570832002661) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (53/2048:ℚ) (27/1024:ℚ) pw274.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((53/2048:ℚ):ℝ) ((27/1024:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw274 (B:=(53/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (45/2048:ℚ) pw138.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((45/2048:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111001110010 : Fin 3 → ℚ := ![(1185/8192:ℚ), (2537/8192:ℚ), (-8029301/8388608:ℚ)]

private def mixed_110000000000111001110010 : ℚ := (-17/2:ℚ)

private def form_110000000000111001110010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111001110010 mixed_110000000000111001110010

private theorem check_110000000000111001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111001110010) (cross:=mixed_110000000000111001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111001110010) (ps:=profiles) box_110000000000111001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt47 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_110000000000111001110011 : RayRectangle := box_11000000000011100111001.half true true

private theorem check_110000000000111001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111001110011) (main:=2) ![(3029/1048576:ℚ), (2331/1048576:ℚ), (1:ℚ)] ![(3317/1048576:ℚ), (2573/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100111001 :=
  adaptiveCornerCheck_split box_11000000000011100111001 true check_110000000000111001110010 check_110000000000111001110011

private theorem check_1100000000001110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110011100 :=
  adaptiveCornerCheck_split box_1100000000001110011100 false check_11000000000011100111000 check_11000000000011100111001

private def box_1100000000001110011101 : RayRectangle := box_110000000000111001110.half true true

private theorem check_1100000000001110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001110011101) (main:=2) ![(1469/524288:ℚ), (1207/524288:ℚ), (1:ℚ)] ![(3317/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001110 :=
  adaptiveCornerCheck_split box_110000000000111001110 true check_1100000000001110011100 check_1100000000001110011101

private def box_110000000000111001111 : RayRectangle := box_11000000000011100111.half false true

private theorem check_110000000000111001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111001111) (main:=2) ![(3121/1048576:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100111 :=
  adaptiveCornerCheck_split box_11000000000011100111 false check_110000000000111001110 check_110000000000111001111

private theorem check_1100000000001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110011 :=
  adaptiveCornerCheck_split box_1100000000001110011 true check_11000000000011100110 check_11000000000011100111

private theorem check_110000000000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001 :=
  adaptiveCornerCheck_split box_110000000000111001 false check_1100000000001110010 check_1100000000001110011

private theorem check_11000000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100 :=
  adaptiveCornerCheck_split box_11000000000011100 true check_110000000000111000 check_110000000000111001

private def box_11000000000011101 : RayRectangle := box_1100000000001110.half false true

private def box_110000000000111010 : RayRectangle := box_11000000000011101.half true false

private def box_1100000000001110100 : RayRectangle := box_110000000000111010.half true false

private def box_11000000000011101000 : RayRectangle := box_1100000000001110100.half false false

private def pw275 := cornerPower qLo qHi (16747173/16777216:ℚ) (9971632908010,9971632908013) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (324955/16777216:ℚ) (19280709309,19280709313) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (488795/16777216:ℚ) (36824974506,36824974510) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (15993509/16777216:ℚ) (9269805079963,9269805079971) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw84,pw98,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (16743753/16777216:ℚ) (9968405573873,9968405573876) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (295607/16777216:ℚ) (16594629496,16594629500) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (524983/16777216:ℚ) (41238759353,41238759358) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (15990089/16777216:ℚ) (9266663524172,9266663524180) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw109,pw3,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (33531279/33554432:ℚ) (9989065757361,9989065757364) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (612977/33554432:ℚ) (17573191076,17573191079) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1006193/33554432:ℚ) (38547248452,38547248456) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (31958415/33554432:ℚ) (9256670571904,9256670571912) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw109,pw98,![pw283,pw284,pw285,pw286]⟩

private def shift_11000000000011101000 : Fin 3 → ℚ := ![(-25967/4096:ℚ), (-175145/16384:ℚ), (-6376273/8388608:ℚ)]

private def mixed_11000000000011101000 : ℚ := (22619/64:ℚ)

private def form_11000000000011101000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101000 mixed_11000000000011101000

private theorem check_11000000000011101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101000) (cross:=mixed_11000000000011101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101000) (ps:=profiles) box_11000000000011101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_11000000000011101001 : RayRectangle := box_1100000000001110100.half false true

private def box_110000000000111010010 : RayRectangle := box_11000000000011101001.half true false

private def pw287 := cornerPower qLo qHi (17/1024:ℚ) (15100900715,15100900719) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (33515215/33554432:ℚ) (9981481962482,9981481962485) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (596273/33554432:ℚ) (16820256365,16820256369) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1022257/33554432:ℚ) (39527197653,39527197657) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (31975119/33554432:ℚ) (9264340219888,9264340219896) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw109,pw287,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (4193331/4194304:ℚ) (9996323433223,9996323433226) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (70605/4194304:ℚ) (15436710810,15436710814) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (132045/4194304:ℚ) (41637503367,41637503371) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3992627/4194304:ℚ) (9248684307389,9248684307396) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw18,pw287,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower (2-qHi) (2-qLo) (512/15:ℚ) (43283926848452,43283926850084) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (15/512:ℚ) (1/32:ℚ) pw296.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((15/512:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw296 (B:=(15/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (17/1024:ℚ) pw32.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010010 : Fin 3 → ℚ := ![(-739/128:ℚ), (-89715/8192:ℚ), (-6468833/8388608:ℚ)]

private def mixed_110000000000111010010 : ℚ := (11207/32:ℚ)

private def form_110000000000111010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010010 mixed_110000000000111010010

private theorem check_110000000000111010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010010) (cross:=mixed_110000000000111010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010010) (ps:=profiles) box_110000000000111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt15 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_110000000000111010011 : RayRectangle := box_11000000000011101001.half true true

private def box_1100000000001110100110 : RayRectangle := box_110000000000111010011.half false false

private def pw297 := cornerPower qLo qHi (31/1024:ℚ) (39132699910,39132699915) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (33531003/33554432:ℚ) (9988935440148,9988935440151) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (580485/33554432:ℚ) (16119858747,16119858750) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1039237/33554432:ℚ) (40572862708,40572862713) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (31958139/33554432:ℚ) (9256543866087,9256543866095) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw297,pw287,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (8386803/8388608:ℚ) (9996589806957,9996589806960) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (149261/8388608:ℚ) (16854740951,16854740955) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (255757/8388608:ℚ) (39574458890,39574458894) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (7985395/8388608:ℚ) (9248943147494,9248943147502) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw297,pw98,![pw302,pw303,pw304,pw305]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (15/512:ℚ) (31/1024:ℚ) pw296.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((15/512:ℚ):ℝ) ((31/1024:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw296 (B:=(15/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw306 := cornerPower (2-qHi) (2-qLo) (1024/17:ℚ) (54790456989898,54790456992295) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (17/1024:ℚ) (9/512:ℚ) pw306.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((17/1024:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(17/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110100110 : Fin 3 → ℚ := ![(3061/16384:ℚ), (2335/8192:ℚ), (-16065221/16777216:ℚ)]

private def mixed_1100000000001110100110 : ℚ := (-145/16:ℚ)

private def form_1100000000001110100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110100110 mixed_1100000000001110100110

private theorem check_1100000000001110100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110100110) (cross:=mixed_1100000000001110100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110100110) (ps:=profiles) box_1100000000001110100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1100000000001110100111 : RayRectangle := box_110000000000111010011.half false true

private def box_11000000000011101001110 : RayRectangle := box_1100000000001110100111.half true false

private def box_110000000000111010011100 : RayRectangle := box_11000000000011101001110.half false false

private def pw307 := cornerPower qLo qHi (35/2048:ℚ) (15810883800,15810883804) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16769563/16777216:ℚ) (9992771089308,9992771089311) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (294373/16777216:ℚ) (16484967509,16484967512) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (515557/16777216:ℚ) (40071373689,40071373693) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (15974939/16777216:ℚ) (9252751710402,9252751710410) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw297,pw307,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (63/2048:ℚ) (40137793564,40137793569) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (8384711/8388608:ℚ) (9992637920893,9992637920896) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (143161/8388608:ℚ) (15776112268,15776112272) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (261945/8388608:ℚ) (41102760612,41102760616) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (7987399/8388608:ℚ) (9252622270349,9252622270357) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw312,pw287,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (33547003/33554432:ℚ) (9996491097235,9996491097239) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (580869/33554432:ℚ) (16136763329,16136763333) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (1039621/33554432:ℚ) (40596626635,40596626639) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (31941371/33554432:ℚ) (9248847229483,9248847229491) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw312,pw307,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower (2-qHi) (2-qLo) (1024/31:ℚ) (42698865705385,42698865706980) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (31/1024:ℚ) (63/2048:ℚ) pw321.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((31/1024:ℚ):ℝ) ((63/2048:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw321 (B:=(31/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (17/1024:ℚ) (35/2048:ℚ) pw306.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((17/1024:ℚ):ℝ) ((35/2048:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(17/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010011100 : Fin 3 → ℚ := ![(1575/8192:ℚ), (2301/8192:ℚ), (-16067351/16777216:ℚ)]

private def mixed_110000000000111010011100 : ℚ := (-9:ℚ)

private def form_110000000000111010011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010011100 mixed_110000000000111010011100

private theorem check_110000000000111010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010011100) (cross:=mixed_110000000000111010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010011100) (ps:=profiles) box_110000000000111010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_110000000000111010011101 : RayRectangle := box_11000000000011101001110.half false true

private def box_1100000000001110100111010 : RayRectangle := box_110000000000111010011101.half true false

private def pw322 := cornerPower qLo qHi (69/4096:ℚ) (15454387471,15454387474) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2096433/2097152:ℚ) (9994566565706,9994566565709) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (36047/2097152:ℚ) (15955864410,15955864414) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (65231/2097152:ℚ) (40849125160,40849125165) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1996593/2097152:ℚ) (9250736744218,9250736744226) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw312,pw322,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (33550751/33554432:ℚ) (9998261314699,9998261314702) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (568929/33554432:ℚ) (15614204568,15614204572) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1052257/33554432:ℚ) (41381468373,41381468378) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (31936927/33554432:ℚ) (9246807796583,9246807796591) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw18,pw322,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower (2-qHi) (2-qLo) (2048/63:ℚ) (42416252986675,42416252988252) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (63/2048:ℚ) (1/32:ℚ) pw331.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((63/2048:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(63/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw332 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (17/1024:ℚ) (69/4096:ℚ) pw306.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((17/1024:ℚ):ℝ) ((69/4096:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw306 (B:=(17/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110100111010 : Fin 3 → ℚ := ![(105/512:ℚ), (1209/4096:ℚ), (-4018415/4194304:ℚ)]

private def mixed_1100000000001110100111010 : ℚ := (-19/2:ℚ)

private def form_1100000000001110100111010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110100111010 mixed_1100000000001110100111010

private theorem check_1100000000001110100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110100111010) (cross:=mixed_1100000000001110100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110100111010) (ps:=profiles) box_1100000000001110100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt62 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1100000000001110100111011 : RayRectangle := box_110000000000111010011101.half true true

private def box_11000000000011101001110110 : RayRectangle := box_1100000000001110100111011.half false false

private def pw333 := cornerPower qLo qHi (127/4096:ℚ) (40643860299,40643860304) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (8386711/8388608:ℚ) (9996416002521,9996416002524) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (143209/8388608:ℚ) (15784496785,15784496789) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (261993/8388608:ℚ) (41114698964,41114698968) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (7985303/8388608:ℚ) (9248774258611,9248774258619) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw333,pw322,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (2096933/2097152:ℚ) (9998344916410,9998344916413) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (36059/2097152:ℚ) (15964284054,15964284058) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (65243/2097152:ℚ) (40861036273,40861036277) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1996069/2097152:ℚ) (9246889021947,9246889021955) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw333,pw307,![pw338,pw339,pw340,pw341]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (63/2048:ℚ) (127/4096:ℚ) pw331.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((63/2048:ℚ):ℝ) ((127/4096:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(63/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw342 := cornerPower (2-qHi) (2-qLo) (4096/69:ℚ) (54459482622625,54459482624999) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (69/4096:ℚ) (35/2048:ℚ) pw342.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((69/4096:ℚ):ℝ) ((35/2048:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(69/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101001110110 : Fin 3 → ℚ := ![(801/4096:ℚ), (1155/4096:ℚ), (-16069367/16777216:ℚ)]

private def mixed_11000000000011101001110110 : ℚ := (-9:ℚ)

private def form_11000000000011101001110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101001110110 mixed_11000000000011101001110110

private theorem check_11000000000011101001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101001110110) (cross:=mixed_11000000000011101001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101001110110) (ps:=profiles) box_11000000000011101001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_11000000000011101001110111 : RayRectangle := box_1100000000001110100111011.half false true

private def box_110000000000111010011101110 : RayRectangle := box_11000000000011101001110111.half true false

private def pw343 := cornerPower qLo qHi (139/8192:ℚ) (15632260567,15632260571) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (33548887/33554432:ℚ) (9997380914606,9997380914609) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (574889/33554432:ℚ) (15874252716,15874252720) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (1045929/33554432:ℚ) (40987733084,40987733088) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (31939159/33554432:ℚ) (9247832081467,9247832081475) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw333,pw343,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (16776399/16777216:ℚ) (9999228181885,9999228181888) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (285489/16777216:ℚ) (15703428170,15703428173) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (525105/16777216:ℚ) (41253949735,41253949739) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (15967439/16777216:ℚ) (9245867528909,9245867528917) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw18,pw343,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower (2-qHi) (2-qLo) (4096/127:ℚ) (42277315601562,42277315603131) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (127/4096:ℚ) (1/32:ℚ) pw352.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((127/4096:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(127/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw353 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (69/4096:ℚ) (139/8192:ℚ) pw342.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((69/4096:ℚ):ℝ) ((139/8192:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(69/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010011101110 : Fin 3 → ℚ := ![(741/4096:ℚ), (513/2048:ℚ), (-16061609/16777216:ℚ)]

private def mixed_110000000000111010011101110 : ℚ := (-8:ℚ)

private def form_110000000000111010011101110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010011101110 mixed_110000000000111010011101110

private theorem check_110000000000111010011101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010011101110) (cross:=mixed_110000000000111010011101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010011101110) (ps:=profiles) box_110000000000111010011101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt69 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_110000000000111010011101111 : RayRectangle := box_11000000000011101001110111.half true true

private def box_1100000000001110100111011110 : RayRectangle := box_110000000000111010011101111.half false false

private def pw354 := cornerPower qLo qHi (255/8192:ℚ) (40897770270,40897770275) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (8387711/8388608:ℚ) (9998305240989,9998305240992) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (143233/8388608:ℚ) (15788689661,15788689664) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (262017/8388608:ℚ) (41120668620,41120668624) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (7984255/8388608:ℚ) (9246850474284,9246850474292) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw354,pw343,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (33552887/33554432:ℚ) (9999270220372,9999270220375) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (574985/33554432:ℚ) (15878454375,15878454378) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (1046025/33554432:ℚ) (40993695929,40993695934) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (31934967/33554432:ℚ) (9245908369476,9245908369484) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw354,pw307,![pw359,pw360,pw361,pw362]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (127/4096:ℚ) (255/8192:ℚ) pw352.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((127/4096:ℚ):ℝ) ((255/8192:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(127/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw363 := cornerPower (2-qHi) (2-qLo) (8192/139:ℚ) (54296529605795,54296529608158) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (139/8192:ℚ) (35/2048:ℚ) pw363.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((139/8192:ℚ):ℝ) ((35/2048:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw363 (B:=(139/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110100111011110 : Fin 3 → ℚ := ![(369/2048:ℚ), (515/2048:ℚ), (-8030753/8388608:ℚ)]

private def mixed_1100000000001110100111011110 : ℚ := (-8:ℚ)

private def form_1100000000001110100111011110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110100111011110 mixed_1100000000001110100111011110

private theorem check_1100000000001110100111011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110100111011110) (cross:=mixed_1100000000001110100111011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110100111011110) (ps:=profiles) box_1100000000001110100111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt71 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1100000000001110100111011111 : RayRectangle := box_110000000000111010011101111.half false true

private def box_11000000000011101001110111110 : RayRectangle := box_1100000000001110100111011111.half true false

private def pw364 := cornerPower qLo qHi (279/16384:ℚ) (15721478556,15721478560) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (16775933/16777216:ℚ) (9998787962552,9998787962555) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (286979/16777216:ℚ) (15833526678,15833526682) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (523523/16777216:ℚ) (41057133084,41057133088) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (15967997/16777216:ℚ) (9246379646897,9246379646905) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw354,pw364,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (33553821/33554432:ℚ) (9999711392243,9999711392246) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (572003/33554432:ℚ) (15748132116,15748132120) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (1049187/33554432:ℚ) (41190276012,41190276016) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (31933853/33554432:ℚ) (9245397178870,9245397178877) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw18,pw364,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (8192/255:ℚ) (42208426037166,42208426038730) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (255/8192:ℚ) (1/32:ℚ) pw373.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((255/8192:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw373 (B:=(255/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw374 := cornerPower qLo qHi (1/32768:ℚ) (696916,696919) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (139/8192:ℚ) (279/16384:ℚ) pw363.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((139/8192:ℚ):ℝ) ((279/16384:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw363 (B:=(139/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101001110111110 : Fin 3 → ℚ := ![(93/512:ℚ), (257/1024:ℚ), (-4015533/4194304:ℚ)]

private def mixed_11000000000011101001110111110 : ℚ := (-8:ℚ)

private def form_11000000000011101001110111110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101001110111110 mixed_11000000000011101001110111110

private theorem check_11000000000011101001110111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101001110111110) (cross:=mixed_11000000000011101001110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101001110111110) (ps:=profiles) box_11000000000011101001110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw17,pw34] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_11000000000011101001110111111 : RayRectangle := box_1100000000001110100111011111.half true true

private theorem check_11000000000011101001110111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001110111111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101001110111111) (main:=2) ![⟨(41024943989,41024943994),
    (1313860917903,1313860917955),
    (1316872427980,1316872428031)⟩,⟨(15766157789,15766157793),
    (923228332233,923228332276),
    (925162572169,925162572212)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110100111011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111011111 :=
  adaptiveCornerCheck_split box_1100000000001110100111011111 true check_11000000000011101001110111110 check_11000000000011101001110111111

private theorem check_110000000000111010011101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011101111 :=
  adaptiveCornerCheck_split box_110000000000111010011101111 false check_1100000000001110100111011110 check_1100000000001110100111011111

private theorem check_11000000000011101001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001110111 :=
  adaptiveCornerCheck_split box_11000000000011101001110111 true check_110000000000111010011101110 check_110000000000111010011101111

private theorem check_1100000000001110100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111011 :=
  adaptiveCornerCheck_split box_1100000000001110100111011 false check_11000000000011101001110110 check_11000000000011101001110111

private theorem check_110000000000111010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011101 :=
  adaptiveCornerCheck_split box_110000000000111010011101 true check_1100000000001110100111010 check_1100000000001110100111011

private theorem check_11000000000011101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001110 :=
  adaptiveCornerCheck_split box_11000000000011101001110 false check_110000000000111010011100 check_110000000000111010011101

private def box_11000000000011101001111 : RayRectangle := box_1100000000001110100111.half true true

private def box_110000000000111010011110 : RayRectangle := box_11000000000011101001111.half false false

private def box_1100000000001110100111100 : RayRectangle := box_110000000000111010011110.half true false

private def pw375 := cornerPower qLo qHi (71/4096:ℚ) (16170371784,16170371788) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (33543173/33554432:ℚ) (9994682269873,9994682269876) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (592891/33554432:ℚ) (16669297565,16669297569) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (1027067/33554432:ℚ) (39822384417,39822384421) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (31945733/33554432:ℚ) (9250849192506,9250849192513) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw297,pw375,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (8387767/8388608:ℚ) (9998411042240,9998411042243) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (146249/8388608:ℚ) (16318855953,16318855957) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (258889/8388608:ℚ) (40345323896,40345323900) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (7984311/8388608:ℚ) (9246953268184,9246953268192) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw312,pw375,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower (2-qHi) (2-qLo) (2048/35:ℚ) (54135227080144,54135227082496) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (35/2048:ℚ) (71/4096:ℚ) pw384.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((35/2048:ℚ):ℝ) ((71/4096:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw384 (B:=(35/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110100111100 : Fin 3 → ℚ := ![(1575/8192:ℚ), (1165/4096:ℚ), (-8034183/8388608:ℚ)]

private def mixed_1100000000001110100111100 : ℚ := (-9:ℚ)

private def form_1100000000001110100111100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110100111100 mixed_1100000000001110100111100

private theorem check_1100000000001110100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110100111100) (cross:=mixed_1100000000001110100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110100111100) (ps:=profiles) box_1100000000001110100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt78 pt67 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap38Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1100000000001110100111101 : RayRectangle := box_110000000000111010011110.half true true

private def box_11000000000011101001111010 : RayRectangle := box_1100000000001110100111101.half false false

private def pw385 := cornerPower qLo qHi (125/4096:ℚ) (39634070846,39634070851) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (33547125/33554432:ℚ) (9996548717220,9996548717223) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (588939/33554432:ℚ) (16493533508,16493533512) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1031307/33554432:ℚ) (40083262204,40083262208) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (31941493/33554432:ℚ) (9248903219856,9248903219864) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw385,pw375,![pw386,pw387,pw388,pw389]⟩

private def pw390 := cornerPower qLo qHi (33551173/33554432:ℚ) (9998460636718,9998460636721) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (593083/33554432:ℚ) (16677854216,16677854220) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (1027259/33554432:ℚ) (39834184157,39834184161) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (31937349/33554432:ℚ) (9247001452970,9247001452978) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw385,pw98,![pw390,pw391,pw392,pw393]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (31/1024:ℚ) (125/4096:ℚ) pw321.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((31/1024:ℚ):ℝ) ((125/4096:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw321 (B:=(31/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw394 := cornerPower (2-qHi) (2-qLo) (4096/71:ℚ) (53817460871111,53817460873441) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (71/4096:ℚ) (9/512:ℚ) pw394.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((71/4096:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw394 (B:=(71/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101001111010 : Fin 3 → ℚ := ![(783/4096:ℚ), (1173/4096:ℚ), (-2008547/2097152:ℚ)]

private def mixed_11000000000011101001111010 : ℚ := (-9:ℚ)

private def form_11000000000011101001111010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101001111010 mixed_11000000000011101001111010

private theorem check_11000000000011101001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101001111010) (cross:=mixed_11000000000011101001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101001111010) (ps:=profiles) box_11000000000011101001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt64 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_11000000000011101001111011 : RayRectangle := box_1100000000001110100111101.half false true

private def box_110000000000111010011110110 : RayRectangle := box_11000000000011101001111011.half true false

private def pw395 := cornerPower qLo qHi (143/8192:ℚ) (16351232145,16351232149) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (16774575/16777216:ℚ) (9997505132413,9997505132416) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (295505/16777216:ℚ) (16585554882,16585554886) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (514641/16777216:ℚ) (39958590022,39958590026) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (15969711/16777216:ℚ) (9247952777292,9247952777300) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw385,pw395,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (16776549/16777216:ℚ) (9999369884910,9999369884913) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (293531/16777216:ℚ) (16410295543,16410295547) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (516763/16777216:ℚ) (40220042811,40220042816) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (15967589/16777216:ℚ) (9246005194006,9246005194014) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw312,pw395,![pw400,pw401,pw402,pw403]⟩

private def pw404 := cornerPower (2-qHi) (2-qLo) (4096/125:ℚ) (42556759524814,42556759526400) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (125/4096:ℚ) (63/2048:ℚ) pw404.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((125/4096:ℚ):ℝ) ((63/2048:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw404 (B:=(125/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (71/4096:ℚ) (143/8192:ℚ) pw394.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((71/4096:ℚ):ℝ) ((143/8192:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw394 (B:=(71/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010011110110 : Fin 3 → ℚ := ![(863/4096:ℚ), (81/256:ℚ), (-8039117/8388608:ℚ)]

private def mixed_110000000000111010011110110 : ℚ := (-10:ℚ)

private def form_110000000000111010011110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010011110110 mixed_110000000000111010011110110

private theorem check_110000000000111010011110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010011110110) (cross:=mixed_110000000000111010011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010011110110) (ps:=profiles) box_110000000000111010011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_110000000000111010011110111 : RayRectangle := box_11000000000011101001111011.half true true

private def box_1100000000001110100111101110 : RayRectangle := box_110000000000111010011110111.half false false

private def pw405 := cornerPower qLo qHi (251/8192:ℚ) (39885638720,39885638724) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (33551125/33554432:ℚ) (9998437964945,9998437964948) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (589035/33554432:ℚ) (16497794928,16497794932) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (1031403/33554432:ℚ) (40089176147,40089176151) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (31937301/33554432:ℚ) (9246979425628,9246979425636) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw405,pw395,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (16776575/16777216:ℚ) (9999394446842,9999394446845) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (295553/16777216:ℚ) (16589825061,16589825064) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (514689/16777216:ℚ) (39964497170,39964497174) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (15967615/16777216:ℚ) (9246029056033,9246029056041) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw405,pw98,![pw410,pw411,pw412,pw413]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (125/4096:ℚ) (251/8192:ℚ) pw404.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((125/4096:ℚ):ℝ) ((251/8192:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw404 (B:=(125/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw414 := cornerPower (2-qHi) (2-qLo) (8192/143:ℚ) (53660942557726,53660942560045) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (143/8192:ℚ) (9/512:ℚ) pw414.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((143/8192:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw414 (B:=(143/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110100111101110 : Fin 3 → ℚ := ![(359/2048:ℚ), (525/2048:ℚ), (-16060395/16777216:ℚ)]

private def mixed_1100000000001110100111101110 : ℚ := (-8:ℚ)

private def form_1100000000001110100111101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110100111101110 mixed_1100000000001110100111101110

private theorem check_1100000000001110100111101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110100111101110) (cross:=mixed_1100000000001110100111101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110100111101110) (ps:=profiles) box_1100000000001110100111101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt81 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1100000000001110100111101111 : RayRectangle := box_110000000000111010011110111.half false true

private theorem check_1100000000001110100111101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111101111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110100111101111) (main:=2) ![⟨(40011642831,40011642836),
    (1301765547434,1301765547486),
    (1304796844803,1304796844855)⟩,⟨(16441940468,16441940472),
    (936708347869,936708347912),
    (940534548644,940534548688)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246617353965,9246617353973),
    (9714326826874,9714326826882),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010011110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011110111 :=
  adaptiveCornerCheck_split box_110000000000111010011110111 false check_1100000000001110100111101110 check_1100000000001110100111101111

private theorem check_11000000000011101001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111011 :=
  adaptiveCornerCheck_split box_11000000000011101001111011 true check_110000000000111010011110110 check_110000000000111010011110111

private theorem check_1100000000001110100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111101 :=
  adaptiveCornerCheck_split box_1100000000001110100111101 false check_11000000000011101001111010 check_11000000000011101001111011

private theorem check_110000000000111010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011110 :=
  adaptiveCornerCheck_split box_110000000000111010011110 true check_1100000000001110100111100 check_1100000000001110100111101

private def box_110000000000111010011111 : RayRectangle := box_11000000000011101001111.half false true

private def box_1100000000001110100111110 : RayRectangle := box_110000000000111010011111.half true false

private def box_11000000000011101001111100 : RayRectangle := box_1100000000001110100111110.half false false

private def box_110000000000111010011111000 : RayRectangle := box_11000000000011101001111100.half true false

private def pw415 := cornerPower qLo qHi (141/8192:ℚ) (15990254941,15990254945) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (33549037/33554432:ℚ) (9997451761194,9997451761197) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (582931/33554432:ℚ) (16227649193,16227649197) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (1037587/33554432:ℚ) (40470810544,40470810548) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (31939309/33554432:ℚ) (9247900919319,9247900919327) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw312,pw415,![pw416,pw417,pw418,pw419]⟩

private def pw420 := cornerPower qLo qHi (16776483/16777216:ℚ) (9999307535488,9999307535491) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (289501/16777216:ℚ) (16054635018,16054635021) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (520925/16777216:ℚ) (40734670192,40734670196) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (15967523/16777216:ℚ) (9245944621271,9245944621278) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw333,pw415,![pw420,pw421,pw422,pw423]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (35/2048:ℚ) (141/8192:ℚ) pw384.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((35/2048:ℚ):ℝ) ((141/8192:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw384 (B:=(35/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010011111000 : Fin 3 → ℚ := ![(731/4096:ℚ), (259/1024:ℚ), (-16061037/16777216:ℚ)]

private def mixed_110000000000111010011111000 : ℚ := (-8:ℚ)

private def form_110000000000111010011111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010011111000 mixed_110000000000111010011111000

private theorem check_110000000000111010011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010011111000) (cross:=mixed_110000000000111010011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010011111000) (ps:=profiles) box_110000000000111010011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt86 pt71 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap42Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_110000000000111010011111001 : RayRectangle := box_11000000000011101001111100.half true true

private def box_1100000000001110100111110010 : RayRectangle := box_110000000000111010011111001.half false false

private def pw424 := cornerPower qLo qHi (253/8192:ℚ) (40390534411,40390534416) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (33551003/33554432:ℚ) (9998380340941,9998380340944) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (580965/33554432:ℚ) (16140990497,16140990500) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1039717/33554432:ℚ) (40602568419,40602568423) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (31937179/33554432:ℚ) (9246923439553,9246923439561) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw424,pw415,![pw425,pw426,pw427,pw428]⟩

private def pw429 := cornerPower qLo qHi (33553037/33554432:ℚ) (9999341071901,9999341071904) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (583027/33554432:ℚ) (16231885132,16231885135) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (1037683/33554432:ℚ) (40476745525,40476745530) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (31935117/33554432:ℚ) (9245977202042,9245977202050) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw424,pw375,![pw429,pw430,pw431,pw432]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (63/2048:ℚ) (253/8192:ℚ) pw331.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((63/2048:ℚ):ℝ) ((253/8192:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(63/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw433 := cornerPower (2-qHi) (2-qLo) (8192/141:ℚ) (53975546717180,53975546719521) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (141/8192:ℚ) (71/4096:ℚ) pw433.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((141/8192:ℚ):ℝ) ((71/4096:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw433 (B:=(141/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110100111110010 : Fin 3 → ℚ := ![(505/2048:ℚ), (773/2048:ℚ), (-8048307/8388608:ℚ)]

private def mixed_1100000000001110100111110010 : ℚ := (-12:ℚ)

private def form_1100000000001110100111110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110100111110010 mixed_1100000000001110100111110010

private theorem check_1100000000001110100111110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110100111110010) (cross:=mixed_1100000000001110100111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110100111110010) (ps:=profiles) box_1100000000001110100111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt79 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1100000000001110100111110011 : RayRectangle := box_110000000000111010011111001.half false true

private def box_11000000000011101001111100110 : RayRectangle := box_1100000000001110100111110011.half true false

private def pw434 := cornerPower qLo qHi (283/16384:ℚ) (16080220287,16080220291) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (8388005/8388608:ℚ) (9998860702163,9998860702166) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (145499/8388608:ℚ) (16186414267,16186414270) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (259675/8388608:ℚ) (40539638956,40539638961) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (7984037/8388608:ℚ) (9246450316330,9246450316338) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw424,pw434,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (33553985/33554432:ℚ) (9999788857853,9999788857856) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (580031/33554432:ℚ) (16099881036,16099881040) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (1040831/33554432:ℚ) (40671541337,40671541341) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (31934017/33554432:ℚ) (9245472434282,9245472434290) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw333,pw434,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower (2-qHi) (2-qLo) (8192/253:ℚ) (42346590023396,42346590024969) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (253/8192:ℚ) (127/4096:ℚ) pw443.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((253/8192:ℚ):ℝ) ((127/4096:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw443 (B:=(253/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (141/8192:ℚ) (283/16384:ℚ) pw433.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((141/8192:ℚ):ℝ) ((283/16384:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw433 (B:=(141/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101001111100110 : Fin 3 → ℚ := ![(649/2048:ℚ), (513/1024:ℚ), (-8066523/8388608:ℚ)]

private def mixed_11000000000011101001111100110 : ℚ := (-16:ℚ)

private def form_11000000000011101001111100110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101001111100110 mixed_11000000000011101001111100110

private theorem check_11000000000011101001111100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101001111100110) (cross:=mixed_11000000000011101001111100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101001111100110) (ps:=profiles) box_11000000000011101001111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt90 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_11000000000011101001111100111 : RayRectangle := box_1100000000001110100111110011.half true true

private theorem check_11000000000011101001111100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111100111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101001111100111) (main:=2) ![⟨(40517124285,40517124290),
    (1307823153797,1307823153849),
    (1310844502293,1310844502345)⟩,⟨(16125272784,16125272788),
    (930948159747,930948159790),
    (932871025841,932871025884)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110100111110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111110011 :=
  adaptiveCornerCheck_split box_1100000000001110100111110011 true check_11000000000011101001111100110 check_11000000000011101001111100111

private theorem check_110000000000111010011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111001 :=
  adaptiveCornerCheck_split box_110000000000111010011111001 false check_1100000000001110100111110010 check_1100000000001110100111110011

private theorem check_11000000000011101001111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111100 :=
  adaptiveCornerCheck_split box_11000000000011101001111100 true check_110000000000111010011111000 check_110000000000111010011111001

private def box_11000000000011101001111101 : RayRectangle := box_1100000000001110100111110.half false true

private def box_110000000000111010011111010 : RayRectangle := box_11000000000011101001111101.half true false

private def box_1100000000001110100111110100 : RayRectangle := box_110000000000111010011111010.half false false

private def box_11000000000011101001111101000 : RayRectangle := box_1100000000001110100111110100.half true false

private def pw444 := cornerPower qLo qHi (281/16384:ℚ) (15900476021,15900476024) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (33551947/33554432:ℚ) (9998826221673,9998826221676) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (577973/33554432:ℚ) (16009436012,16009436016) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (1042869/33554432:ℚ) (40797835175,40797835180) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (31936075/33554432:ℚ) (9246416817159,9246416817167) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw333,pw444,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (8388477/8388608:ℚ) (9999752486777,9999752486780) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (144003/8388608:ℚ) (15923429037,15923429040) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (261251/8388608:ℚ) (40930294985,40930294990) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (7983485/8388608:ℚ) (9245437100920,9245437100928) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw354,pw444,![pw449,pw450,pw451,pw452]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (35/2048:ℚ) (281/16384:ℚ) pw384.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((35/2048:ℚ):ℝ) ((281/16384:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw384 (B:=(35/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101001111101000 : Fin 3 → ℚ := ![(649/2048:ℚ), (513/1024:ℚ), (-8066523/8388608:ℚ)]

private def mixed_11000000000011101001111101000 : ℚ := (-16:ℚ)

private def form_11000000000011101001111101000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101001111101000 mixed_11000000000011101001111101000

private theorem check_11000000000011101001111101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101001111101000) (cross:=mixed_11000000000011101001111101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101001111101000) (ps:=profiles) box_11000000000011101001111101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt92 pt75 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap46Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_11000000000011101001111101001 : RayRectangle := box_1100000000001110100111110100.half true true

private theorem check_11000000000011101001111101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111101001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101001111101001) (main:=2) ![⟨(40770742334,40770742338),
    (1310844502293,1310844502345),
    (1313860917903,1313860917955)⟩,⟨(15945342161,15945342164),
    (927093947143,927093947186),
    (929022471571,929022471614)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110100111110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111110100 :=
  adaptiveCornerCheck_split box_1100000000001110100111110100 true check_11000000000011101001111101000 check_11000000000011101001111101001

private def box_1100000000001110100111110101 : RayRectangle := box_110000000000111010011111010.half false true

private theorem check_1100000000001110100111110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111110101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110100111110101) (main:=2) ![⟨(41024943989,41024943994),
    (1313860917903,1313860917955),
    (1316872427980,1316872428031)⟩,⟨(15900476021,15900476024),
    (925162572169,925162572212),
    (929022471571,929022471614)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9713597905866,9713597905874),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010011111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111010 :=
  adaptiveCornerCheck_split box_110000000000111010011111010 false check_1100000000001110100111110100 check_1100000000001110100111110101

private def box_110000000000111010011111011 : RayRectangle := box_11000000000011101001111101.half true true

private theorem check_110000000000111010011111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111010011111011) (main:=2) ![⟨(40897770270,40897770275),
    (1310844502293,1310844502345),
    (1316872427980,1316872428031)⟩,⟨(16080220287,16080220291),
    (929022471571,929022471614),
    (932871025841,932871025884)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9243798054791,9243798054799),
    (9712868946045,9712868946053),
    (9715055709078,9715055709086)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101001111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111101 :=
  adaptiveCornerCheck_split box_11000000000011101001111101 true check_110000000000111010011111010 check_110000000000111010011111011

private theorem check_1100000000001110100111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111110 :=
  adaptiveCornerCheck_split box_1100000000001110100111110 false check_11000000000011101001111100 check_11000000000011101001111101

private def box_1100000000001110100111111 : RayRectangle := box_110000000000111010011111.half true true

private def box_11000000000011101001111110 : RayRectangle := box_1100000000001110100111111.half false false

private def box_110000000000111010011111100 : RayRectangle := box_11000000000011101001111110.half true false

private def box_1100000000001110100111111000 : RayRectangle := box_110000000000111010011111100.half false false

private def box_11000000000011101001111110000 : RayRectangle := box_1100000000001110100111111000.half true false

private def pw453 := cornerPower qLo qHi (285/16384:ℚ) (16260709161,16260709164) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (33552083/33554432:ℚ) (9998890459333,9998890459336) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (586029/33554432:ℚ) (16364552177,16364552180) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (1034541/33554432:ℚ) (40282665378,40282665383) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (31936211/33554432:ℚ) (9246479226611,9246479226618) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw312,pw453,![pw454,pw455,pw456,pw457]⟩

private def pw458 := cornerPower qLo qHi (33554053/33554432:ℚ) (9999820977805,9999820977808) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (584059/33554432:ℚ) (16277447229,16277447233) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (1036667/33554432:ℚ) (40413949930,40413949935) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (31934085/33554432:ℚ) (9245503637813,9245503637821) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw424,pw453,![pw458,pw459,pw460,pw461]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (71/4096:ℚ) (285/16384:ℚ) pw394.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((71/4096:ℚ):ℝ) ((285/16384:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw394 (B:=(71/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101001111110000 : Fin 3 → ℚ := ![(363/2048:ℚ), (261/1024:ℚ), (-4015243/4194304:ℚ)]

private def mixed_11000000000011101001111110000 : ℚ := (-8:ℚ)

private def form_11000000000011101001111110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101001111110000 mixed_11000000000011101001111110000

private theorem check_11000000000011101001111110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101001111110000) (cross:=mixed_11000000000011101001111110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101001111110000) (ps:=profiles) box_11000000000011101001111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt94 pt89 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap58Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_11000000000011101001111110001 : RayRectangle := box_1100000000001110100111111000.half true true

private theorem check_11000000000011101001111110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111110001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101001111110001) (main:=2) ![⟨(40264090798,40264090802),
    (1304796844803,1304796844855),
    (1307823153797,1307823153849)⟩,⟨(16305947469,16305947472),
    (934791083904,934791083947),
    (936708347869,936708347912)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246147448735,9246147448743),
    (9714326826874,9714326826882),
    (9715420135630,9715420135639)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110100111111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111111000 :=
  adaptiveCornerCheck_split box_1100000000001110100111111000 true check_11000000000011101001111110000 check_11000000000011101001111110001

private def box_1100000000001110100111111001 : RayRectangle := box_110000000000111010011111100.half false true

private theorem check_1100000000001110100111111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001110100111111001) (main:=2) ![(4019/1048576:ℚ), (1595/1048576:ℚ), (1:ℚ)] ![(4287/1048576:ℚ), (863/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111010011111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111100 :=
  adaptiveCornerCheck_split box_110000000000111010011111100 false check_1100000000001110100111111000 check_1100000000001110100111111001

private def box_110000000000111010011111101 : RayRectangle := box_11000000000011101001111110.half true true

private theorem check_110000000000111010011111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111010011111101) (main:=2) ![(1997/524288:ℚ), (1613/1048576:ℚ), (1:ℚ)] ![(4287/1048576:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011101001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111110 :=
  adaptiveCornerCheck_split box_11000000000011101001111110 true check_110000000000111010011111100 check_110000000000111010011111101

private def box_11000000000011101001111111 : RayRectangle := box_1100000000001110100111111.half false true

private theorem check_11000000000011101001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011101001111111) (main:=2) ![(1011/262144:ℚ), (1595/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001110100111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111111 :=
  adaptiveCornerCheck_split box_1100000000001110100111111 false check_11000000000011101001111110 check_11000000000011101001111111

private theorem check_110000000000111010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011111 :=
  adaptiveCornerCheck_split box_110000000000111010011111 true check_1100000000001110100111110 check_1100000000001110100111111

private theorem check_11000000000011101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001111 :=
  adaptiveCornerCheck_split box_11000000000011101001111 false check_110000000000111010011110 check_110000000000111010011111

private theorem check_1100000000001110100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100111 :=
  adaptiveCornerCheck_split box_1100000000001110100111 true check_11000000000011101001110 check_11000000000011101001111

private theorem check_110000000000111010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010011 :=
  adaptiveCornerCheck_split box_110000000000111010011 false check_1100000000001110100110 check_1100000000001110100111

private theorem check_11000000000011101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101001 :=
  adaptiveCornerCheck_split box_11000000000011101001 true check_110000000000111010010 check_110000000000111010011

private theorem check_1100000000001110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110100 :=
  adaptiveCornerCheck_split box_1100000000001110100 false check_11000000000011101000 check_11000000000011101001

private def box_1100000000001110101 : RayRectangle := box_110000000000111010.half true true

private def box_11000000000011101010 : RayRectangle := box_1100000000001110101.half false false

private def box_110000000000111010100 : RayRectangle := box_11000000000011101010.half false false

private def pw462 := cornerPower qLo qHi (29/1024:ℚ) (35207358344,35207358348) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (16757603/16777216:ℚ) (9981477714189,9981477714192) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (314525/16777216:ℚ) (18309107503,18309107506) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (494749/16777216:ℚ) (37538460495,37538460499) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (15987555/16777216:ℚ) (9264336086903,9264336086911) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw462,pw98,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (33546621/33554432:ℚ) (9996310681354,9996310681357) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (663171/33554432:ℚ) (19907961162,19907961166) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (958083/33554432:ℚ) (35667141228,35667141233) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (31940989/33554432:ℚ) (9248671916174,9248671916182) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw462,pw89,![pw467,pw468,pw469,pw470]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (29/1024:ℚ) pw108.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((29/1024:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010100 : Fin 3 → ℚ := ![(-21885/8192:ℚ), (-125261/32768:ℚ), (-14710789/16777216:ℚ)]

private def mixed_110000000000111010100 : ℚ := (2183/16:ℚ)

private def form_110000000000111010100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010100 mixed_110000000000111010100

private theorem check_110000000000111010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010100) (cross:=mixed_110000000000111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010100) (ps:=profiles) box_110000000000111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt34 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap64Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_110000000000111010101 : RayRectangle := box_11000000000011101010.half false true

private def box_1100000000001110101010 : RayRectangle := box_110000000000111010101.half true false

private def pw471 := cornerPower qLo qHi (19/1024:ℚ) (18012083763,18012083767) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (4191373/4194304:ℚ) (9988926469059,9988926469062) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (80755/4194304:ℚ) (19099056516,19099056520) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (121715/4194304:ℚ) (36594187025,36594187030) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (3994765/4194304:ℚ) (9256535143609,9256535143616) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw462,pw471,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (524175/524288:ℚ) (9996584139403,9996584139406) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (9841/524288:ℚ) (18344826413,18344826416) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (15473/524288:ℚ) (37585010617,37585010621) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (499087/524288:ℚ) (9248937640230,9248937640237) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw109,pw471,![pw476,pw477,pw478,pw479]⟩

private def pw480 := cornerPower (2-qHi) (2-qLo) (1024/29:ℚ) (43897254440226,43897254441897) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (29/1024:ℚ) (15/512:ℚ) pw480.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((29/1024:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw480 (B:=(29/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (19/1024:ℚ) pw118.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((19/1024:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101010 : Fin 3 → ℚ := ![(2885/16384:ℚ), (4753/16384:ℚ), (-16062515/16777216:ℚ)]

private def mixed_1100000000001110101010 : ℚ := (-143/16:ℚ)

private def form_1100000000001110101010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101010 mixed_1100000000001110101010

private theorem check_1100000000001110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101010) (cross:=mixed_1100000000001110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101010) (ps:=profiles) box_1100000000001110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt60 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1100000000001110101011 : RayRectangle := box_110000000000111010101.half true true

private def box_11000000000011101010110 : RayRectangle := box_1100000000001110101011.half false false

private def box_110000000000111010101100 : RayRectangle := box_11000000000011101010110.half true false

private def pw481 := cornerPower qLo qHi (39/2048:ℚ) (18769121099,18769121103) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (8384705/8388608:ℚ) (9992626587441,9992626587444) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (163647/8388608:ℚ) (19501134604,19501134608) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (241471/8388608:ℚ) (36128529241,36128529246) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (7987393/8388608:ℚ) (9252611254205,9252611254213) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw462,pw481,![pw482,pw483,pw484,pw485]⟩

private def pw486 := cornerPower qLo qHi (59/2048:ℚ) (36174307904,36174307909) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (33539109/33554432:ℚ) (9992763061406,9992763061409) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (637915/33554432:ℚ) (18719748869,18719748873) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (981979/33554432:ℚ) (37087360007,37087360011) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (31949861/33554432:ℚ) (9252743907259,9252743907267) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw486,pw471,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (33546981/33554432:ℚ) (9996480706759,9996480706762) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (646427/33554432:ℚ) (19117193227,19117193231) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (974107/33554432:ℚ) (36617241671,36617241675) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (31941349/33554432:ℚ) (9248837132872,9248837132880) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw486,pw481,![pw491,pw492,pw493,pw494]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (29/1024:ℚ) (59/2048:ℚ) pw480.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((29/1024:ℚ):ℝ) ((59/2048:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw480 (B:=(29/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw495 := cornerPower (2-qHi) (2-qLo) (1024/19:ℚ) (52318666886042,52318666888269) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (19/1024:ℚ) (39/2048:ℚ) pw495.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((19/1024:ℚ):ℝ) ((39/2048:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw495 (B:=(19/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010101100 : Fin 3 → ℚ := ![(1435/8192:ℚ), (611/2048:ℚ), (-8032047/8388608:ℚ)]

private def mixed_110000000000111010101100 : ℚ := (-9:ℚ)

private def form_110000000000111010101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010101100 mixed_110000000000111010101100

private theorem check_110000000000111010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010101100) (cross:=mixed_110000000000111010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010101100) (ps:=profiles) box_110000000000111010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_110000000000111010101101 : RayRectangle := box_11000000000011101010110.half true true

private def box_1100000000001110101011010 : RayRectangle := box_110000000000111010101101.half false false

private def pw496 := cornerPower qLo qHi (117/4096:ℚ) (35689624507,35689624511) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (33542905/33554432:ℚ) (9994555703708,9994555703711) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (650503/33554432:ℚ) (19308600004,19308600008) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (969991/33554432:ℚ) (36372315073,36372315078) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (31945465/33554432:ℚ) (9250726187874,9250726187882) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw496,pw481,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower qLo qHi (33550723/33554432:ℚ) (9998248089593,9998248089596) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (659069/33554432:ℚ) (19713143276,19713143280) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (962173/33554432:ℚ) (35908770232,35908770236) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (31936899/33554432:ℚ) (9246794947397,9246794947405) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw496,pw89,![pw501,pw502,pw503,pw504]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (29/1024:ℚ) (117/4096:ℚ) pw480.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((29/1024:ℚ):ℝ) ((117/4096:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw480 (B:=(29/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw505 := cornerPower (2-qHi) (2-qLo) (2048/39:ℚ) (51757659243446,51757659245635) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (39/2048:ℚ) (5/256:ℚ) pw505.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((39/2048:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw505 (B:=(39/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101011010 : Fin 3 → ℚ := ![(337/2048:ℚ), (2363/8192:ℚ), (-16060413/16777216:ℚ)]

private def mixed_1100000000001110101011010 : ℚ := (-17/2:ℚ)

private def form_1100000000001110101011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101011010 mixed_1100000000001110101011010

private theorem check_1100000000001110101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101011010) (cross:=mixed_1100000000001110101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101011010) (ps:=profiles) box_1100000000001110101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt97 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_1100000000001110101011011 : RayRectangle := box_110000000000111010101101.half false true

private def box_11000000000011101010110110 : RayRectangle := box_1100000000001110101011011.half true false

private def pw506 := cornerPower qLo qHi (79/4096:ℚ) (19151937834,19151937838) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (16773409/16777216:ℚ) (9996403722902,9996403722905) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (327391/16777216:ℚ) (19510295758,19510295762) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (483039/16777216:ℚ) (36140031193,36140031198) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (15970593/16777216:ℚ) (9248762326288,9248762326296) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw496,pw506,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (33550903/33554432:ℚ) (9998333108243,9998333108246) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (650697/33554432:ℚ) (19317727677,19317727681) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (970185/33554432:ℚ) (36383845606,36383845610) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (31937079/33554432:ℚ) (9246877549422,9246877549430) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw486,pw506,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower (2-qHi) (2-qLo) (4096/117:ℚ) (43741145396571,43741145398232) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (117/4096:ℚ) (59/2048:ℚ) pw515.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((117/4096:ℚ):ℝ) ((59/2048:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw515 (B:=(117/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (39/2048:ℚ) (79/4096:ℚ) pw505.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((39/2048:ℚ):ℝ) ((79/4096:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw505 (B:=(39/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101010110110 : Fin 3 → ℚ := ![(361/2048:ℚ), (309/1024:ℚ), (-16065717/16777216:ℚ)]

private def mixed_11000000000011101010110110 : ℚ := (-9:ℚ)

private def form_11000000000011101010110110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101010110110 mixed_11000000000011101010110110

private theorem check_11000000000011101010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101010110110) (cross:=mixed_11000000000011101010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101010110110) (ps:=profiles) box_11000000000011101010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt105 pt102 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_11000000000011101010110111 : RayRectangle := box_1100000000001110101011011.half true true

private theorem check_11000000000011101010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010110111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101010110111) (main:=2) ![⟨(35931664586,35931664591),
    (1249441897313,1249441897363),
    (1255677671039,1255677671090)⟩,⟨(19344414074,19344414078),
    (992991612343,992991612387),
    (1000325106974,1000325107019)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9248497063022,9248497063029),
    (9714326826874,9714326826882),
    (9717242122932,9717242122940)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011011 :=
  adaptiveCornerCheck_split box_1100000000001110101011011 true check_11000000000011101010110110 check_11000000000011101010110111

private theorem check_110000000000111010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101101 :=
  adaptiveCornerCheck_split box_110000000000111010101101 false check_1100000000001110101011010 check_1100000000001110101011011

private theorem check_11000000000011101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010110 :=
  adaptiveCornerCheck_split box_11000000000011101010110 true check_110000000000111010101100 check_110000000000111010101101

private def box_11000000000011101010111 : RayRectangle := box_1100000000001110101011.half false true

private def box_110000000000111010101110 : RayRectangle := box_11000000000011101010111.half true false

private def box_1100000000001110101011100 : RayRectangle := box_110000000000111010101110.half false false

private def pw516 := cornerPower qLo qHi (119/4096:ℚ) (36661400014,36661400018) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (33543159/33554432:ℚ) (9994675658193,9994675658196) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (633865/33554432:ℚ) (18531729187,18531729191) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (986121/33554432:ℚ) (37335609259,37335609263) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (31945719/33554432:ℚ) (9250842766876,9250842766883) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw516,pw471,![pw517,pw518,pw519,pw520]⟩

private def pw521 := cornerPower qLo qHi (4193881/4194304:ℚ) (9998401595683,9998401595686) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (80295/4194304:ℚ) (18926911448,18926911451) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (122279/4194304:ℚ) (36863311947,36863311952) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (3992153/4194304:ℚ) (9246944090140,9246944090148) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw516,pw481,![pw521,pw522,pw523,pw524]⟩

private def pw525 := cornerPower (2-qHi) (2-qLo) (2048/59:ℚ) (43586913055794,43586913057445) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (59/2048:ℚ) (119/4096:ℚ) pw525.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((59/2048:ℚ):ℝ) ((119/4096:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw525 (B:=(59/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101011100 : Fin 3 → ℚ := ![(173/1024:ℚ), (1163/4096:ℚ), (-16061085/16777216:ℚ)]

private def mixed_1100000000001110101011100 : ℚ := (-17/2:ℚ)

private def form_1100000000001110101011100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101011100 mixed_1100000000001110101011100

private theorem check_1100000000001110101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101011100) (cross:=mixed_1100000000001110101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101011100) (ps:=profiles) box_1100000000001110101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt102 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap73Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_1100000000001110101011101 : RayRectangle := box_110000000000111010101110.half false true

private def box_11000000000011101010111010 : RayRectangle := box_1100000000001110101011101.half true false

private def pw526 := cornerPower qLo qHi (77/4096:ℚ) (18389164622,18389164626) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (8386777/8388608:ℚ) (9996540688199,9996540688202) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (159527/8388608:ℚ) (18728726297,18728726301) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (245543/8388608:ℚ) (37098913811,37098913815) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (7985369/8388608:ℚ) (9248895417912,9248895417919) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw516,pw526,![pw527,pw528,pw529,pw530]⟩

private def pw531 := cornerPower qLo qHi (33551157/33554432:ℚ) (9998453079458,9998453079461) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (634059/33554432:ℚ) (18540719582,18540719586) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (986315/33554432:ℚ) (37347251558,37347251562) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (31937333/33554432:ℚ) (9246994110521,9246994110528) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw109,pw526,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower (2-qHi) (2-qLo) (4096/119:ℚ) (43434519236977,43434519238618) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (119/4096:ℚ) (15/512:ℚ) pw535.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((119/4096:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw535 (B:=(119/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (19/1024:ℚ) (77/4096:ℚ) pw495.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((19/1024:ℚ):ℝ) ((77/4096:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw495 (B:=(19/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101010111010 : Fin 3 → ℚ := ![(663/4096:ℚ), (1099/4096:ℚ), (-4014323/4194304:ℚ)]

private def mixed_11000000000011101010111010 : ℚ := (-8:ℚ)

private def form_11000000000011101010111010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101010111010 mixed_11000000000011101010111010

private theorem check_11000000000011101010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101010111010) (cross:=mixed_11000000000011101010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101010111010) (ps:=profiles) box_11000000000011101010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt109 pt99 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_11000000000011101010111011 : RayRectangle := box_1100000000001110101011101.half true true

private def box_110000000000111010101110110 : RayRectangle := box_11000000000011101010111011.half false false

private def pw536 := cornerPower qLo qHi (239/8192:ℚ) (36905846699,36905846704) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (16774567/16777216:ℚ) (9997497575420,9997497575423) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (318041/16777216:ℚ) (18634565782,18634565786) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (492121/16777216:ℚ) (37222916337,37222916341) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (15969703/16777216:ℚ) (9247945434563,9247945434571) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw536,pw526,![pw537,pw538,pw539,pw540]⟩

private def pw541 := cornerPower qLo qHi (16776539/16777216:ℚ) (9999360438018,9999360438021) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (320165/16777216:ℚ) (18832197376,18832197379) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (490149/16777216:ℚ) (36986784351,36986784355) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (15967579/16777216:ℚ) (9245996016310,9245996016318) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw536,pw481,![pw541,pw542,pw543,pw544]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (119/4096:ℚ) (239/8192:ℚ) pw535.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((119/4096:ℚ):ℝ) ((239/8192:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw535 (B:=(119/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw545 := cornerPower (2-qHi) (2-qLo) (4096/77:ℚ) (52035585588721,52035585590928) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (77/4096:ℚ) (39/2048:ℚ) pw545.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((77/4096:ℚ):ℝ) ((39/2048:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw545 (B:=(77/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010101110110 : Fin 3 → ℚ := ![(165/1024:ℚ), (277/1024:ℚ), (-4014407/4194304:ℚ)]

private def mixed_110000000000111010101110110 : ℚ := (-8:ℚ)

private def form_110000000000111010101110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010101110110 mixed_110000000000111010101110110

private theorem check_110000000000111010101110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010101110110) (cross:=mixed_110000000000111010101110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010101110110) (ps:=profiles) box_110000000000111010101110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt108 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_110000000000111010101110111 : RayRectangle := box_11000000000011101010111011.half false true

private theorem check_110000000000111010101110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101110111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111010101110111) (main:=2) ![⟨(37028294742,37028294747),
    (1264990360549,1264990360600),
    (1268083794387,1268083794438)⟩,⟨(18578784375,18578784379),
    (978208029865,978208029909),
    (985619487545,985619487589)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9247557190866,9247557190874),
    (9714326826874,9714326826882),
    (9716513357100,9716513357108)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010111011 :=
  adaptiveCornerCheck_split box_11000000000011101010111011 false check_110000000000111010101110110 check_110000000000111010101110111

private theorem check_1100000000001110101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011101 :=
  adaptiveCornerCheck_split box_1100000000001110101011101 true check_11000000000011101010111010 check_11000000000011101010111011

private theorem check_110000000000111010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101110 :=
  adaptiveCornerCheck_split box_110000000000111010101110 false check_1100000000001110101011100 check_1100000000001110101011101

private def box_110000000000111010101111 : RayRectangle := box_11000000000011101010111.half true true

private def box_1100000000001110101011110 : RayRectangle := box_110000000000111010101111.half true false

private def box_11000000000011101010111100 : RayRectangle := box_1100000000001110101011110.half false false

private def box_110000000000111010101111000 : RayRectangle := box_11000000000011101010111100.half false false

private def pw546 := cornerPower qLo qHi (237/8192:ℚ) (36417553399,36417553403) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (33549015/33554432:ℚ) (9997441370350,9997441370353) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (644393/33554432:ℚ) (19021941131,19021941135) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (976169/33554432:ℚ) (36740170950,36740170955) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (31939287/33554432:ℚ) (9247890823089,9247890823097) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw546,pw481,![pw547,pw548,pw549,pw550]⟩

private def pw551 := cornerPower qLo qHi (16776471/16777216:ℚ) (9999296199245,9999296199248) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (324329/16777216:ℚ) (19221872613,19221872617) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (486121/16777216:ℚ) (36506187861,36506187865) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (15967511/16777216:ℚ) (9245933608062,9245933608069) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw546,pw506,![pw551,pw552,pw553,pw554]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (59/2048:ℚ) (237/8192:ℚ) pw525.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((59/2048:ℚ):ℝ) ((237/8192:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw525 (B:=(59/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010101111000 : Fin 3 → ℚ := ![(101/512:ℚ), (677/2048:ℚ), (-16075865/16777216:ℚ)]

private def mixed_110000000000111010101111000 : ℚ := (-10:ℚ)

private def form_110000000000111010101111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010101111000 mixed_110000000000111010101111000

private theorem check_110000000000111010101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010101111000) (cross:=mixed_110000000000111010101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010101111000) (ps:=profiles) box_110000000000111010101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt106 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap78Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_110000000000111010101111001 : RayRectangle := box_11000000000011101010111100.half false true

private theorem check_110000000000111010101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101111001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111010101111001) (main:=2) ![⟨(36539401632,36539401636),
    (1258787331033,1258787331084),
    (1261891550096,1261891550147)⟩,⟨(18960172884,18960172887),
    (985619487545,985619487589),
    (992991612343,992991612387)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9247557190866,9247557190874),
    (9714326826874,9714326826882),
    (9716513357100,9716513357108)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010111100 :=
  adaptiveCornerCheck_split box_11000000000011101010111100 false check_110000000000111010101111000 check_110000000000111010101111001

private def box_11000000000011101010111101 : RayRectangle := box_1100000000001110101011110.half false true

private theorem check_11000000000011101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011101010111101) (main:=2) ![(3645/1048576:ℚ), (927/524288:ℚ), (1:ℚ)] ![(3919/1048576:ℚ), (1011/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001110101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011110 :=
  adaptiveCornerCheck_split box_1100000000001110101011110 false check_11000000000011101010111100 check_11000000000011101010111101

private def box_1100000000001110101011111 : RayRectangle := box_110000000000111010101111.half true true

private theorem check_1100000000001110101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001110101011111) (main:=2) ![(899/262144:ℚ), (473/262144:ℚ), (1:ℚ)] ![(3919/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101111 :=
  adaptiveCornerCheck_split box_110000000000111010101111 true check_1100000000001110101011110 check_1100000000001110101011111

private theorem check_11000000000011101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010111 :=
  adaptiveCornerCheck_split box_11000000000011101010111 true check_110000000000111010101110 check_110000000000111010101111

private theorem check_1100000000001110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101011 :=
  adaptiveCornerCheck_split box_1100000000001110101011 false check_11000000000011101010110 check_11000000000011101010111

private theorem check_110000000000111010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010101 :=
  adaptiveCornerCheck_split box_110000000000111010101 true check_1100000000001110101010 check_1100000000001110101011

private theorem check_11000000000011101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101010 :=
  adaptiveCornerCheck_split box_11000000000011101010 false check_110000000000111010100 check_110000000000111010101

private def box_11000000000011101011 : RayRectangle := box_1100000000001110101.half false true

private def box_110000000000111010110 : RayRectangle := box_11000000000011101011.half true false

private def box_1100000000001110101100 : RayRectangle := box_110000000000111010110.half false false

private def box_11000000000011101011000 : RayRectangle := box_1100000000001110101100.half true false

private def box_110000000000111010110000 : RayRectangle := box_11000000000011101011000.half false false

private def pw555 := cornerPower qLo qHi (37/2048:ℚ) (17266611770,17266611774) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (33539257/33554432:ℚ) (9992832951454,9992832951457) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (621383/33554432:ℚ) (17956677493,17956677497) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (998215/33554432:ℚ) (38063949690,38063949694) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (31950009/33554432:ℚ) (9252811840583,9252811840591) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw109,pw555,![pw556,pw557,pw558,pw559]⟩

private def pw560 := cornerPower qLo qHi (61/2048:ℚ) (38137044887,38137044891) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (33539263/33554432:ℚ) (9992835784838,9992835784841) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (604993/33554432:ℚ) (17211793415,17211793419) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (1014593/33554432:ℚ) (39058539612,39058539616) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (31950015/33554432:ℚ) (9252814594641,9252814594649) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw560,pw98,![pw561,pw562,pw563,pw564]⟩

private def pw565 := cornerPower qLo qHi (33547277/33554432:ℚ) (9996620506226,9996620506229) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (613363/33554432:ℚ) (17590733626,17590733629) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (1006579/33554432:ℚ) (38570688965,38570688969) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (31941645/33554432:ℚ) (9248972978529,9248972978537) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw560,pw555,![pw565,pw566,pw567,pw568]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (15/512:ℚ) (61/2048:ℚ) pw296.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((15/512:ℚ):ℝ) ((61/2048:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw296 (B:=(15/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap80Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (37/2048:ℚ) pw118.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((37/2048:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010110000 : Fin 3 → ℚ := ![(47/256:ℚ), (1187/4096:ℚ), (-16065575/16777216:ℚ)]

private def mixed_110000000000111010110000 : ℚ := (-9:ℚ)

private def form_110000000000111010110000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010110000 mixed_110000000000111010110000

private theorem check_110000000000111010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010110000) (cross:=mixed_110000000000111010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010110000) (ps:=profiles) box_110000000000111010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_110000000000111010110001 : RayRectangle := box_11000000000011101011000.half false true

private def box_1100000000001110101100010 : RayRectangle := box_110000000000111010110001.half true false

private def pw569 := cornerPower qLo qHi (73/4096:ℚ) (16898252817,16898252820) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (33543275/33554432:ℚ) (9994730440733,9994730440736) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (609173/33554432:ℚ) (17400656445,17400656448) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (1010581/33554432:ℚ) (38814027035,38814027039) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (31945835/33554432:ℚ) (9250896007860,9250896007867) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw560,pw569,![pw570,pw571,pw572,pw573]⟩

private def pw574 := cornerPower qLo qHi (33551241/33554432:ℚ) (9998492755095,9998492755098) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (601207/33554432:ℚ) (17041389701,17041389705) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (1018999/33554432:ℚ) (39327716989,39327716993) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (31937417/33554432:ℚ) (9247032658405,9247032658413) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw297,pw569,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower (2-qHi) (2-qLo) (2048/61:ℚ) (42988003204572,42988003206185) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (61/2048:ℚ) (31/1024:ℚ) pw578.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((61/2048:ℚ):ℝ) ((31/1024:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw578 (B:=(61/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (73/4096:ℚ) pw118.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((73/4096:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101100010 : Fin 3 → ℚ := ![(1467/8192:ℚ), (1121/4096:ℚ), (-8031479/8388608:ℚ)]

private def mixed_1100000000001110101100010 : ℚ := (-17/2:ℚ)

private def form_1100000000001110101100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101100010 mixed_1100000000001110101100010

private theorem check_1100000000001110101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101100010) (cross:=mixed_1100000000001110101100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101100010) (ps:=profiles) box_1100000000001110101100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt64 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_1100000000001110101100011 : RayRectangle := box_110000000000111010110001.half true true

private def box_11000000000011101011000110 : RayRectangle := box_1100000000001110101100011.half false false

private def pw579 := cornerPower qLo qHi (123/4096:ℚ) (38633688610,38633688614) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (16773631/16777216:ℚ) (9996613421776,9996613421779) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (302593/16777216:ℚ) (17220496889,17220496892) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (507393/16777216:ℚ) (39070316339,39070316343) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (15970815/16777216:ℚ) (9248966094441,9248966094448) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw579,pw569,![pw580,pw581,pw582,pw583]⟩

private def pw584 := cornerPower qLo qHi (16775637/16777216:ℚ) (9998508341968,9998508341971) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (304683/16777216:ℚ) (17409395038,17409395042) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (505387/16777216:ℚ) (38825776501,38825776505) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (15968725/16777216:ℚ) (9247047802233,9247047802241) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw579,pw555,![pw584,pw585,pw586,pw587]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (61/2048:ℚ) (123/4096:ℚ) pw578.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((61/2048:ℚ):ℝ) ((123/4096:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw578 (B:=(61/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw588 := cornerPower (2-qHi) (2-qLo) (4096/73:ℚ) (53200532473713,53200532476000) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (73/4096:ℚ) (37/2048:ℚ) pw588.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((73/4096:ℚ):ℝ) ((37/2048:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw588 (B:=(73/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101011000110 : Fin 3 → ℚ := ![(839/4096:ℚ), (657/2048:ℚ), (-16076559/16777216:ℚ)]

private def mixed_11000000000011101011000110 : ℚ := (-10:ℚ)

private def form_11000000000011101011000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101011000110 mixed_11000000000011101011000110

private theorem check_11000000000011101011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101011000110) (cross:=mixed_11000000000011101011000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101011000110) (ps:=profiles) box_11000000000011101011000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt117 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap83Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_11000000000011101011000111 : RayRectangle := box_1100000000001110101100011.half false true

private def box_110000000000111010110001110 : RayRectangle := box_11000000000011101011000111.half true false

private def pw589 := cornerPower qLo qHi (147/8192:ℚ) (17082065836,17082065840) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (33549269/33554432:ℚ) (9997561337616,9997561337619) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (607275/33554432:ℚ) (17314805699,17314805703) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (1012779/33554432:ℚ) (38947914635,38947914639) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (31939541/33554432:ℚ) (9248007388901,9248007388909) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw579,pw589,![pw590,pw591,pw592,pw593]⟩

private def pw594 := cornerPower qLo qHi (33553253/33554432:ℚ) (9999443098429,9999443098432) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (603291/33554432:ℚ) (17135110840,17135110844) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (1016987/33554432:ℚ) (39204712489,39204712493) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (31935333/33554432:ℚ) (9246076321270,9246076321277) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw297,pw589,![pw594,pw595,pw596,pw597]⟩

private def pw598 := cornerPower (2-qHi) (2-qLo) (4096/123:ℚ) (42842602862321,42842602863925) (by decide +kernel)

private def gap85Cap : ℚ := cornerBlendUpper qHi (123/4096:ℚ) (31/1024:ℚ) pw598.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((123/4096:ℚ):ℝ) ((31/1024:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw598 (B:=(123/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap86Cap : ℚ := cornerBlendUpper qHi (73/4096:ℚ) (147/8192:ℚ) pw588.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((73/4096:ℚ):ℝ) ((147/8192:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw588 (B:=(73/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010110001110 : Fin 3 → ℚ := ![(847/4096:ℚ), (41/128:ℚ), (-16077397/16777216:ℚ)]

private def mixed_110000000000111010110001110 : ℚ := (-10:ℚ)

private def form_110000000000111010110001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010110001110 mixed_110000000000111010110001110

private theorem check_110000000000111010110001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010110001110) (cross:=mixed_110000000000111010110001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010110001110) (ps:=profiles) box_110000000000111010110001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt122 pt119 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_110000000000111010110001111 : RayRectangle := box_11000000000011101011000111.half true true

private def box_1100000000001110101100011110 : RayRectangle := box_110000000000111010110001111.half false false

private def pw599 := cornerPower qLo qHi (247/8192:ℚ) (38882898811,38882898816) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (16775631/16777216:ℚ) (9998502674013,9998502674016) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (302641/16777216:ℚ) (17224826682,17224826686) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (507441/16777216:ℚ) (39076174680,39076174685) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (15968719/16777216:ℚ) (9247042295385,9247042295393) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw599,pw589,![pw600,pw601,pw602,pw603]⟩

private def pw604 := cornerPower qLo qHi (33553269/33554432:ℚ) (9999450655965,9999450655968) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (607371/33554432:ℚ) (17319144229,17319144232) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (1012875/33554432:ℚ) (38953766197,38953766201) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (31935349/33554432:ℚ) (9246083663450,9246083663458) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw599,pw555,![pw604,pw605,pw606,pw607]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (123/4096:ℚ) (247/8192:ℚ) pw598.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((123/4096:ℚ):ℝ) ((247/8192:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw598 (B:=(123/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw608 := cornerPower (2-qHi) (2-qLo) (8192/147:ℚ) (53050026984893,53050026987170) (by decide +kernel)

private def gap88Cap : ℚ := cornerBlendUpper qHi (147/8192:ℚ) (37/2048:ℚ) pw608.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((147/8192:ℚ):ℝ) ((37/2048:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw608 (B:=(147/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101100011110 : Fin 3 → ℚ := ![(349/2048:ℚ), (535/2048:ℚ), (-4014841/4194304:ℚ)]

private def mixed_1100000000001110101100011110 : ℚ := (-8:ℚ)

private def form_1100000000001110101100011110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101100011110 mixed_1100000000001110101100011110

private theorem check_1100000000001110101100011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101100011110) (cross:=mixed_1100000000001110101100011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101100011110) (ps:=profiles) box_1100000000001110101100011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt121 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap87Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_1100000000001110101100011111 : RayRectangle := box_110000000000111010110001111.half false true

private theorem check_1100000000001110101100011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100011111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110101100011111) (main:=2) ![⟨(39007725561,39007725565),
    (1289589907182,1289589907233),
    (1292641442251,1292641442303)⟩,⟨(17174247318,17174247322),
    (951947505709,951947505753),
    (955730294823,955730294866)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246617353965,9246617353973),
    (9714326826874,9714326826882),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010110001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110001111 :=
  adaptiveCornerCheck_split box_110000000000111010110001111 false check_1100000000001110101100011110 check_1100000000001110101100011111

private theorem check_11000000000011101011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011000111 :=
  adaptiveCornerCheck_split box_11000000000011101011000111 true check_110000000000111010110001110 check_110000000000111010110001111

private theorem check_1100000000001110101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100011 :=
  adaptiveCornerCheck_split box_1100000000001110101100011 false check_11000000000011101011000110 check_11000000000011101011000111

private theorem check_110000000000111010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110001 :=
  adaptiveCornerCheck_split box_110000000000111010110001 true check_1100000000001110101100010 check_1100000000001110101100011

private theorem check_11000000000011101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011000 :=
  adaptiveCornerCheck_split box_11000000000011101011000 false check_110000000000111010110000 check_110000000000111010110001

private def box_11000000000011101011001 : RayRectangle := box_1100000000001110101100.half true true

private def box_110000000000111010110010 : RayRectangle := box_11000000000011101011001.half false false

private def box_1100000000001110101100100 : RayRectangle := box_110000000000111010110010.half true false

private def pw609 := cornerPower qLo qHi (75/4096:ℚ) (17637894167,17637894170) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (33543233/33554432:ℚ) (9994710605663,9994710605666) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (625599/33554432:ℚ) (18150162084,18150162088) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (994239/33554432:ℚ) (37823929041,37823929045) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (31945793/33554432:ℚ) (9250876730939,9250876730946) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw109,pw609,![pw610,pw611,pw612,pw613]⟩

private def pw614 := cornerPower qLo qHi (16775635/16777216:ℚ) (9998506452650,9998506452653) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (308781/16777216:ℚ) (17781982610,17781982613) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (501293/16777216:ℚ) (38328461505,38328461509) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (15968723/16777216:ℚ) (9247045966617,9247045966625) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw560,pw609,![pw614,pw615,pw616,pw617]⟩

private def pw618 := cornerPower (2-qHi) (2-qLo) (2048/37:ℚ) (52900963345933,52900963348200) (by decide +kernel)

private def gap89Cap : ℚ := cornerBlendUpper qHi (37/2048:ℚ) (75/4096:ℚ) pw618.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((37/2048:ℚ):ℝ) ((75/4096:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw618 (B:=(37/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101100100 : Fin 3 → ℚ := ![(715/4096:ℚ), (285/1024:ℚ), (-16062097/16777216:ℚ)]

private def mixed_1100000000001110101100100 : ℚ := (-17/2:ℚ)

private def form_1100000000001110101100100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101100100 mixed_1100000000001110101100100

private theorem check_1100000000001110101100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101100100) (cross:=mixed_1100000000001110101100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101100100) (ps:=profiles) box_1100000000001110101100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt126 pt117 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap79Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_1100000000001110101100101 : RayRectangle := box_110000000000111010110010.half true true

private def box_11000000000011101011001010 : RayRectangle := box_1100000000001110101100101.half false false

private def pw619 := cornerPower qLo qHi (121/4096:ℚ) (37642776778,37642776783) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (4193407/4194304:ℚ) (9996610587996,9996610587999) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (77697/4194304:ℚ) (17965518106,17965518110) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (124801/4194304:ℚ) (38075614847,38075614852) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (3992703/4194304:ℚ) (9248963340806,9248963340814) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw619,pw609,![pw620,pw621,pw622,pw623]⟩

private def pw624 := cornerPower qLo qHi (262119/262144:ℚ) (9998488504131,9998488504134) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (4889/262144:ℚ) (18159037730,18159037733) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (7769/262144:ℚ) (37835566999,37835567004) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (249511/262144:ℚ) (9247028528271,9247028528279) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw619,pw471,![pw624,pw625,pw626,pw627]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (15/512:ℚ) (121/4096:ℚ) pw296.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((15/512:ℚ):ℝ) ((121/4096:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw296 (B:=(15/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw628 := cornerPower (2-qHi) (2-qLo) (4096/75:ℚ) (52607068487412,52607068489659) (by decide +kernel)

private def gap91Cap : ℚ := cornerBlendUpper qHi (75/4096:ℚ) (19/1024:ℚ) pw628.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((75/4096:ℚ):ℝ) ((19/1024:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(75/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101011001010 : Fin 3 → ℚ := ![(187/1024:ℚ), (1209/4096:ℚ), (-4016683/4194304:ℚ)]

private def mixed_11000000000011101011001010 : ℚ := (-9:ℚ)

private def form_11000000000011101011001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101011001010 mixed_11000000000011101011001010

private theorem check_11000000000011101011001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101011001010) (cross:=mixed_11000000000011101011001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101011001010) (ps:=profiles) box_11000000000011101011001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt99 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap90Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_11000000000011101011001011 : RayRectangle := box_1100000000001110101100101.half false true

private def box_110000000000111010110010110 : RayRectangle := box_11000000000011101011001011.half true false

private def pw629 := cornerPower qLo qHi (151/8192:ℚ) (17824626568,17824626572) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (33549245/33554432:ℚ) (9997550002103,9997550002106) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (623683/33554432:ℚ) (18062136363,18062136367) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (996419/33554432:ℚ) (37955460510,37955460515) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (31939517/33554432:ℚ) (9247996374786,9247996374793) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw619,pw629,![pw630,pw631,pw632,pw633]⟩

private def pw634 := cornerPower qLo qHi (2097079/2097152:ℚ) (9999448294235,9999448294238) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (38729/2097152:ℚ) (17878007374,17878007378) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (62537/2097152:ℚ) (38207710397,38207710401) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (1995959/2097152:ℚ) (9246081369018,9246081369026) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw560,pw629,![pw634,pw635,pw636,pw637]⟩

private def pw638 := cornerPower (2-qHi) (2-qLo) (4096/121:ℚ) (43135099847958,43135099849581) (by decide +kernel)

private def gap92Cap : ℚ := cornerBlendUpper qHi (121/4096:ℚ) (61/2048:ℚ) pw638.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((121/4096:ℚ):ℝ) ((61/2048:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw638 (B:=(121/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap93Cap : ℚ := cornerBlendUpper qHi (75/4096:ℚ) (151/8192:ℚ) pw628.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((75/4096:ℚ):ℝ) ((151/8192:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(75/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010110010110 : Fin 3 → ℚ := ![(13/64:ℚ), (83/256:ℚ), (-8038373/8388608:ℚ)]

private def mixed_110000000000111010110010110 : ℚ := (-10:ℚ)

private def form_110000000000111010110010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010110010110 mixed_110000000000111010110010110

private theorem check_110000000000111010110010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010110010110) (cross:=mixed_110000000000111010110010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010110010110) (ps:=profiles) box_110000000000111010110010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap92Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_110000000000111010110010111 : RayRectangle := box_11000000000011101011001011.half true true

private theorem check_110000000000111010110010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110010111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111010110010111) (main:=2) ![⟨(37889613375,37889613380),
    (1274254658593,1274254658644),
    (1280404392322,1280404392373)⟩,⟨(17918264691,17918264695),
    (967015502367,967015502411),
    (970756514486,970756514530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9247557190866,9247557190874),
    (9714326826874,9714326826882),
    (9716513357100,9716513357108)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101011001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011001011 :=
  adaptiveCornerCheck_split box_11000000000011101011001011 true check_110000000000111010110010110 check_110000000000111010110010111

private theorem check_1100000000001110101100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100101 :=
  adaptiveCornerCheck_split box_1100000000001110101100101 false check_11000000000011101011001010 check_11000000000011101011001011

private theorem check_110000000000111010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110010 :=
  adaptiveCornerCheck_split box_110000000000111010110010 true check_1100000000001110101100100 check_1100000000001110101100101

private def box_110000000000111010110011 : RayRectangle := box_11000000000011101011001.half false true

private def box_1100000000001110101100110 : RayRectangle := box_110000000000111010110011.half true false

private def box_11000000000011101011001100 : RayRectangle := box_1100000000001110101100110.half false false

private def box_110000000000111010110011000 : RayRectangle := box_11000000000011101011001100.half true false

private def pw639 := cornerPower qLo qHi (149/8192:ℚ) (17451888560,17451888564) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (33549275/33554432:ℚ) (9997564171495,9997564171498) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (615461/33554432:ℚ) (17686194391,17686194395) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (1004581/33554432:ℚ) (38449413840,38449413844) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (31939547/33554432:ℚ) (9248010142431,9248010142439) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw560,pw639,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower qLo qHi (8388319/8388608:ℚ) (9999453962388,9999453962391) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (152865/8388608:ℚ) (17504310551,17504310555) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (252193/8388608:ℚ) (38703962440,38703962444) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (7983839/8388608:ℚ) (9246086875655,9246086875663) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw579,pw639,![pw644,pw645,pw646,pw647]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (37/2048:ℚ) (149/8192:ℚ) pw618.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((37/2048:ℚ):ℝ) ((149/8192:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw618 (B:=(37/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010110011000 : Fin 3 → ℚ := ![(691/4096:ℚ), (269/1024:ℚ), (-16058947/16777216:ℚ)]

private def mixed_110000000000111010110011000 : ℚ := (-8:ℚ)

private def form_110000000000111010110011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010110011000 mixed_110000000000111010110011000

private theorem check_110000000000111010110011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010110011000) (cross:=mixed_110000000000111010110011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010110011000) (ps:=profiles) box_110000000000111010110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt132 pt121 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap83Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_110000000000111010110011001 : RayRectangle := box_11000000000011101011001100.half true true

private def box_1100000000001110101100110010 : RayRectangle := box_110000000000111010110011001.half false false

private def pw648 := cornerPower qLo qHi (245/8192:ℚ) (38385070301,38385070305) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (33551277/33554432:ℚ) (9998509758957,9998509758960) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (613459/33554432:ℚ) (17595097543,17595097546) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (1006675/33554432:ℚ) (38576519546,38576519550) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (31937453/33554432:ℚ) (9247049178945,9247049178953) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw648,pw639,![pw649,pw650,pw651,pw652]⟩

private def pw653 := cornerPower qLo qHi (16776637/16777216:ℚ) (9999453017695,9999453017698) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (307779/16777216:ℚ) (17690612583,17690612587) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (502339/16777216:ℚ) (38455298315,38455298319) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (15967677/16777216:ℚ) (9246085957882,9246085957890) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw648,pw609,![pw653,pw654,pw655,pw656]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (61/2048:ℚ) (245/8192:ℚ) pw578.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((61/2048:ℚ):ℝ) ((245/8192:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw578 (B:=(61/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw657 := cornerPower (2-qHi) (2-qLo) (8192/149:ℚ) (52753318140748,52753318143005) (by decide +kernel)

private def gap96Cap : ℚ := cornerBlendUpper qHi (149/8192:ℚ) (75/4096:ℚ) pw657.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((149/8192:ℚ):ℝ) ((75/4096:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw657 (B:=(149/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101100110010 : Fin 3 → ℚ := ![(43/256:ℚ), (541/2048:ℚ), (-4014757/4194304:ℚ)]

private def mixed_1100000000001110101100110010 : ℚ := (-8:ℚ)

private def form_1100000000001110101100110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101100110010 mixed_1100000000001110101100110010

private theorem check_1100000000001110101100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101100110010) (cross:=mixed_1100000000001110101100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101100110010) (ps:=profiles) box_1100000000001110101100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt127 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap95Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private def box_1100000000001110101100110011 : RayRectangle := box_110000000000111010110011001.half false true

private theorem check_1100000000001110101100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110101100110011) (main:=2) ![⟨(38509305406,38509305411),
    (1283471411908,1283471411959),
    (1286533240249,1286533240300)⟩,⟨(17544800388,17544800392),
    (959502490596,959502490640),
    (963264193494,963264193538)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246617353965,9246617353973),
    (9714326826874,9714326826882),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010110011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110011001 :=
  adaptiveCornerCheck_split box_110000000000111010110011001 false check_1100000000001110101100110010 check_1100000000001110101100110011

private theorem check_11000000000011101011001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011001100 :=
  adaptiveCornerCheck_split box_11000000000011101011001100 true check_110000000000111010110011000 check_110000000000111010110011001

private def box_11000000000011101011001101 : RayRectangle := box_1100000000001110101100110.half false true

private theorem check_11000000000011101011001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011001101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101011001101) (main:=2) ![⟨(38882898811,38882898816),
    (1286533240249,1286533240300),
    (1292641442251,1292641442303)⟩,⟨(17451888560,17451888564),
    (955730294823,955730294866),
    (963264193494,963264193538)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9712868946045,9712868946053),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110101100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100110 :=
  adaptiveCornerCheck_split box_1100000000001110101100110 false check_11000000000011101011001100 check_11000000000011101011001101

private def box_1100000000001110101100111 : RayRectangle := box_110000000000111010110011.half true true

private theorem check_1100000000001110101100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110101100111) (main:=2) ![⟨(38633688610,38633688614),
    (1280404392322,1280404392373),
    (1292641442251,1292641442303)⟩,⟨(17824626568,17824626572),
    (963264193494,963264193538),
    (970756514486,970756514530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9711410909941,9711410909949),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110011 :=
  adaptiveCornerCheck_split box_110000000000111010110011 true check_1100000000001110101100110 check_1100000000001110101100111

private theorem check_11000000000011101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011001 :=
  adaptiveCornerCheck_split box_11000000000011101011001 false check_110000000000111010110010 check_110000000000111010110011

private theorem check_1100000000001110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101100 :=
  adaptiveCornerCheck_split box_1100000000001110101100 true check_11000000000011101011000 check_11000000000011101011001

private def box_1100000000001110101101 : RayRectangle := box_110000000000111010110.half false true

private def box_11000000000011101011010 : RayRectangle := box_1100000000001110101101.half true false

private def box_110000000000111010110100 : RayRectangle := box_11000000000011101011010.half false false

private def box_1100000000001110101101000 : RayRectangle := box_110000000000111010110100.half true false

private def box_11000000000011101011010000 : RayRectangle := box_1100000000001110101101000.half false false

private def box_110000000000111010110100000 : RayRectangle := box_11000000000011101011010000.half true false

private def pw658 := cornerPower qLo qHi (145/8192:ℚ) (16715174792,16715174796) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (8387307/8388608:ℚ) (9997541972785,9997541972788) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (149781/8388608:ℚ) (16947903242,16947903246) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (255253/8388608:ℚ) (39450924883,39450924887) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (7984875/8388608:ℚ) (9247988573123,9247988573131) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw297,pw658,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower qLo qHi (33553193/33554432:ℚ) (9999414757688,9999414757691) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (595159/33554432:ℚ) (16770476443,16770476447) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (1025239/33554432:ℚ) (39710105691,39710105696) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (31935273/33554432:ℚ) (9246048788111,9246048788119) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw385,pw658,![pw663,pw664,pw665,pw666]⟩

private def gap97Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (145/8192:ℚ) pw118.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((145/8192:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010110100000 : Fin 3 → ℚ := ![(711/4096:ℚ), (33/128:ℚ), (-1003747/1048576:ℚ)]

private def mixed_110000000000111010110100000 : ℚ := (-8:ℚ)

private def form_110000000000111010110100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010110100000 mixed_110000000000111010110100000

private theorem check_110000000000111010110100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010110100000) (cross:=mixed_110000000000111010110100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010110100000) (ps:=profiles) box_110000000000111010110100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt136 pt81 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap51Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_110000000000111010110100001 : RayRectangle := box_11000000000011101011010000.half true true

private def box_1100000000001110101101000010 : RayRectangle := box_110000000000111010110100001.half false false

private def pw667 := cornerPower qLo qHi (249/8192:ℚ) (39383090917,39383090921) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (8387803/8388608:ℚ) (9998479057547,9998479057550) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (149285/8388608:ℚ) (16859036577,16859036580) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (255781/8388608:ℚ) (39580345017,39580345021) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (7984347/8388608:ℚ) (9247019350200,9247019350208) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw667,pw658,![pw668,pw669,pw670,pw671]⟩

private def pw672 := cornerPower qLo qHi (33553227/33554432:ℚ) (9999430817438,9999430817441) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (599221/33554432:ℚ) (16952252454,16952252458) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (1021109/33554432:ℚ) (39456865467,39456865471) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (31935307/33554432:ℚ) (9246064390231,9246064390239) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw667,pw569,![pw672,pw673,pw674,pw675]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (31/1024:ℚ) (249/8192:ℚ) pw321.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((31/1024:ℚ):ℝ) ((249/8192:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw321 (B:=(31/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw676 := cornerPower (2-qHi) (2-qLo) (8192/145:ℚ) (53352503778869,53352503781166) (by decide +kernel)

private def gap99Cap : ℚ := cornerBlendUpper qHi (145/8192:ℚ) (73/4096:ℚ) pw676.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((145/8192:ℚ):ℝ) ((73/4096:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw676 (B:=(145/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110101101000010 : Fin 3 → ℚ := ![(177/1024:ℚ), (531/2048:ℚ), (-16060015/16777216:ℚ)]

private def mixed_1100000000001110101101000010 : ℚ := (-8:ℚ)

private def form_1100000000001110101101000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110101101000010 mixed_1100000000001110101101000010

private theorem check_1100000000001110101101000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101101000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110101101000010) (cross:=mixed_1100000000001110101101000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110101101000010) (ps:=profiles) box_1100000000001110101101000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt119 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap98Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_1100000000001110101101000011 : RayRectangle := box_110000000000111010110100001.half false true

private theorem check_1100000000001110101101000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101101000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110101101000011) (main:=2) ![⟨(39508507328,39508507332),
    (1295687874714,1295687874765),
    (1298729233544,1298729233595)⟩,⟨(16806621799,16806621803),
    (944349737295,944349737339),
    (948154021136,948154021180)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9246617353965,9246617353973),
    (9714326826874,9714326826882),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010110100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110100001 :=
  adaptiveCornerCheck_split box_110000000000111010110100001 false check_1100000000001110101101000010 check_1100000000001110101101000011

private theorem check_11000000000011101011010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011010000 :=
  adaptiveCornerCheck_split box_11000000000011101011010000 true check_110000000000111010110100000 check_110000000000111010110100001

private def box_11000000000011101011010001 : RayRectangle := box_1100000000001110101101000.half false true

private theorem check_11000000000011101011010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011010001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101011010001) (main:=2) ![⟨(39885638720,39885638724),
    (1298729233544,1298729233595),
    (1304796844803,1304796844855)⟩,⟨(16715174792,16715174796),
    (940534548644,940534548688),
    (948154021136,948154021180)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9712868946045,9712868946053),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110101101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101101000 :=
  adaptiveCornerCheck_split box_1100000000001110101101000 false check_11000000000011101011010000 check_11000000000011101011010001

private def box_1100000000001110101101001 : RayRectangle := box_110000000000111010110100.half true true

private theorem check_1100000000001110101101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101101001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110101101001) (main:=2) ![⟨(39634070846,39634070851),
    (1292641442251,1292641442303),
    (1304796844803,1304796844855)⟩,⟨(17082065836,17082065840),
    (948154021136,948154021180),
    (955730294823,955730294866)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9242858358914,9242858358922),
    (9711410909941,9711410909949),
    (9715784552484,9715784552492)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110100 :=
  adaptiveCornerCheck_split box_110000000000111010110100 true check_1100000000001110101101000 check_1100000000001110101101001

private def box_110000000000111010110101 : RayRectangle := box_11000000000011101011010.half false true

private theorem check_110000000000111010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111010110101) (main:=2) ![(1997/524288:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1823/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011010 :=
  adaptiveCornerCheck_split box_11000000000011101011010 false check_110000000000111010110100 check_110000000000111010110101

private def box_11000000000011101011011 : RayRectangle := box_1100000000001110101101.half true true

private theorem check_11000000000011101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011101011011) (main:=2) ![(3893/1048576:ℚ), (213/131072:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (951/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101101 :=
  adaptiveCornerCheck_split box_1100000000001110101101 true check_11000000000011101011010 check_11000000000011101011011

private theorem check_110000000000111010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010110 :=
  adaptiveCornerCheck_split box_110000000000111010110 false check_1100000000001110101100 check_1100000000001110101101

private def box_110000000000111010111 : RayRectangle := box_11000000000011101011.half true true

private def box_1100000000001110101110 : RayRectangle := box_110000000000111010111.half false false

private def box_11000000000011101011100 : RayRectangle := box_1100000000001110101110.half true false

private def box_110000000000111010111000 : RayRectangle := box_11000000000011101011100.half false false

private def box_1100000000001110101110000 : RayRectangle := box_110000000000111010111000.half true false

private def box_11000000000011101011100000 : RayRectangle := box_1100000000001110101110000.half false false

private def box_110000000000111010111000000 : RayRectangle := box_11000000000011101011100000.half true false

private def pw677 := cornerPower qLo qHi (153/8192:ℚ) (18200263770,18200263773) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (8387295/8388608:ℚ) (9997519301781,9997519301784) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (157985/8388608:ℚ) (18442607622,18442607626) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (247073/8388608:ℚ) (37465971351,37465971356) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (7984863/8388608:ℚ) (9247966544913,9247966544921) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw109,pw677,![pw678,pw679,pw680,pw681]⟩

private def pw682 := cornerPower qLo qHi (524269/524288:ℚ) (9999425621635,9999425621638) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (9811/524288:ℚ) (18256268564,18256268567) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (15507/524288:ℚ) (37715994241,37715994246) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (498989/524288:ℚ) (9246059342485,9246059342493) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw619,pw677,![pw682,pw683,pw684,pw685]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (19/1024:ℚ) (153/8192:ℚ) pw495.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((19/1024:ℚ):ℝ) ((153/8192:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw495 (B:=(19/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111010111000000 : Fin 3 → ℚ := ![(21/128:ℚ), (137/512:ℚ), (-501817/524288:ℚ)]

private def mixed_110000000000111010111000000 : ℚ := (-8:ℚ)

private def form_110000000000111010111000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111010111000000 mixed_110000000000111010111000000

private theorem check_110000000000111010111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111010111000000) (cross:=mixed_110000000000111010111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111010111000000) (ps:=profiles) box_110000000000111010111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt140 pt129 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap90Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private def box_110000000000111010111000001 : RayRectangle := box_11000000000011101011100000.half true true

private theorem check_110000000000111010111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010111000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111010111000001) (main:=2) ![⟨(37396536116,37396536120),
    (1268083794387,1268083794438),
    (1274254658593,1274254658644)⟩,⟨(18294624212,18294624216),
    (974487325579,974487325623),
    (978208029865,978208029909)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9247557190866,9247557190874),
    (9714326826874,9714326826882),
    (9716513357100,9716513357108)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011100000 :=
  adaptiveCornerCheck_split box_11000000000011101011100000 true check_110000000000111010111000000 check_110000000000111010111000001

private def box_11000000000011101011100001 : RayRectangle := box_1100000000001110101110000.half false true

private theorem check_11000000000011101011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011101011100001) (main:=2) ![(3743/1048576:ℚ), (889/524288:ℚ), (1:ℚ)] ![(2011/524288:ℚ), (1941/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001110101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101110000 :=
  adaptiveCornerCheck_split box_1100000000001110101110000 false check_11000000000011101011100000 check_11000000000011101011100001

private def box_1100000000001110101110001 : RayRectangle := box_110000000000111010111000.half true true

private theorem check_1100000000001110101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001110101110001) (main:=2) ![(1847/524288:ℚ), (227/131072:ℚ), (1:ℚ)] ![(2011/524288:ℚ), (1981/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010111000 :=
  adaptiveCornerCheck_split box_110000000000111010111000 true check_1100000000001110101110000 check_1100000000001110101110001

private def box_110000000000111010111001 : RayRectangle := box_11000000000011101011100.half false true

private theorem check_110000000000111010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111010111001) (main:=2) ![(3793/1048576:ℚ), (889/524288:ℚ), (1:ℚ)] ![(4127/1048576:ℚ), (1981/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011100 :=
  adaptiveCornerCheck_split box_11000000000011101011100 false check_110000000000111010111000 check_110000000000111010111001

private def box_11000000000011101011101 : RayRectangle := box_1100000000001110101110.half true true

private theorem check_11000000000011101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011101011101) (main:=2) ![(1847/524288:ℚ), (927/524288:ℚ), (1:ℚ)] ![(4127/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101110 :=
  adaptiveCornerCheck_split box_1100000000001110101110 true check_11000000000011101011100 check_11000000000011101011101

private def box_1100000000001110101111 : RayRectangle := box_110000000000111010111.half false true

private theorem check_1100000000001110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001110101111) (main:=2) ![(3893/1048576:ℚ), (889/524288:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010111 :=
  adaptiveCornerCheck_split box_110000000000111010111 false check_1100000000001110101110 check_1100000000001110101111

private theorem check_11000000000011101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101011 :=
  adaptiveCornerCheck_split box_11000000000011101011 true check_110000000000111010110 check_110000000000111010111

private theorem check_1100000000001110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110101 :=
  adaptiveCornerCheck_split box_1100000000001110101 false check_11000000000011101010 check_11000000000011101011

private theorem check_110000000000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111010 :=
  adaptiveCornerCheck_split box_110000000000111010 true check_1100000000001110100 check_1100000000001110101

private def box_110000000000111011 : RayRectangle := box_11000000000011101.half true true

private def box_1100000000001110110 : RayRectangle := box_110000000000111011.half true false

private def box_11000000000011101100 : RayRectangle := box_1100000000001110110.half false false

private def box_110000000000111011000 : RayRectangle := box_11000000000011101100.half true false

private def box_1100000000001110110000 : RayRectangle := box_110000000000111011000.half false false

private def box_11000000000011101100000 : RayRectangle := box_1100000000001110110000.half false false

private def pw686 := cornerPower qLo qHi (57/2048:ℚ) (34250112336,34250112341) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (33538391/33554432:ℚ) (9992424002790,9992424002793) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (671401/33554432:ℚ) (20300959678,20300959682) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (949929/33554432:ℚ) (35187218654,35187218659) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (31949143/33554432:ℚ) (9252414341450,9252414341458) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw686,pw89,![pw687,pw688,pw689,pw690]⟩

private def pw691 := cornerPower qLo qHi (16776909/16777216:ℚ) (9999709975191,9999709975194) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (344371/16777216:ℚ) (21138266472,21138266476) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (467251/16777216:ℚ) (34285809858,34285809862) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (15965901/16777216:ℚ) (9244456046427,9244456046435) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw686,pw226,![pw691,pw692,pw693,pw694]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (57/2048:ℚ) pw108.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((57/2048:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101100000 : Fin 3 → ℚ := ![(327/2048:ℚ), (2445/8192:ℚ), (-16060247/16777216:ℚ)]

private def mixed_11000000000011101100000 : ℚ := (-69/8:ℚ)

private def form_11000000000011101100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101100000 mixed_11000000000011101100000

private theorem check_11000000000011101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101100000) (cross:=mixed_11000000000011101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101100000) (ps:=profiles) box_11000000000011101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt49 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap101Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11000000000011101100001 : RayRectangle := box_1100000000001110110000.half false true

private def box_110000000000111011000010 : RayRectangle := box_11000000000011101100001.half true false

private def box_1100000000001110110000100 : RayRectangle := box_110000000000111011000010.half false false

private def pw695 := cornerPower qLo qHi (41/2048:ℚ) (20317400086,20317400090) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (16773061/16777216:ℚ) (9996075009016,9996075009019) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (340027/16777216:ℚ) (20717206928,20717206932) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (471099/16777216:ℚ) (34734412544,34734412548) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (15970245/16777216:ℚ) (9248442909274,9248442909282) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw686,pw695,![pw696,pw697,pw698,pw699]⟩

private def pw700 := cornerPower qLo qHi (115/4096:ℚ) (34727518043,34727518047) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (33542511/33554432:ℚ) (9994369633629,9994369633632) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (667281/33554432:ℚ) (20103867241,20103867245) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (954001/33554432:ℚ) (35426585718,35426585723) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (31945071/33554432:ℚ) (9250545353803,9250545353811) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw700,pw89,![pw701,pw702,pw703,pw704]⟩

private def pw705 := cornerPower qLo qHi (33550259/33554432:ℚ) (9998028931637,9998028931640) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (675917/33554432:ℚ) (20517810097,20517810101) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (946253/33554432:ℚ) (34971644746,34971644750) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (31936435/33554432:ℚ) (9246582018988,9246582018996) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw700,pw695,![pw705,pw706,pw707,pw708]⟩

private def pw709 := cornerPower (2-qHi) (2-qLo) (2048/57:ℚ) (44215261058332,44215261060023) (by decide +kernel)

private def gap102Cap : ℚ := cornerBlendUpper qHi (57/2048:ℚ) (115/4096:ℚ) pw709.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((57/2048:ℚ):ℝ) ((115/4096:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw709 (B:=(57/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap103Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (41/2048:ℚ) pw128.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((41/2048:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110110000100 : Fin 3 → ℚ := ![(41/256:ℚ), (2399/8192:ℚ), (-16059775/16777216:ℚ)]

private def mixed_1100000000001110110000100 : ℚ := (-17/2:ℚ)

private def form_1100000000001110110000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110110000100 mixed_1100000000001110110000100

private theorem check_1100000000001110110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110110000100) (cross:=mixed_1100000000001110110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110110000100) (ps:=profiles) box_1100000000001110110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap102Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_1100000000001110110000101 : RayRectangle := box_110000000000111011000010.half false true

private def box_11000000000011101100001010 : RayRectangle := box_1100000000001110110000101.half true false

private def pw710 := cornerPower qLo qHi (81/4096:ℚ) (19926092013,19926092017) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (33546389/33554432:ℚ) (9996201109992,9996201109995) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (671595/33554432:ℚ) (20310257731,20310257735) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (950123/33554432:ℚ) (35198609093,35198609098) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (31940757/33554432:ℚ) (9248565443768,9248565443776) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw700,pw710,![pw711,pw712,pw713,pw714]⟩

private def pw715 := cornerPower qLo qHi (8387627/8388608:ℚ) (9998146539889,9998146539892) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (166869/8388608:ℚ) (20113179640,20113179643) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (238549/8388608:ℚ) (35438063555,35438063559) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (7984171/8388608:ℚ) (9246696284224,9246696284232) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw462,pw710,![pw715,pw716,pw717,pw718]⟩

private def pw719 := cornerPower (2-qHi) (2-qLo) (4096/115:ℚ) (44055279498636,44055279500317) (by decide +kernel)

private def gap104Cap : ℚ := cornerBlendUpper qHi (115/4096:ℚ) (29/1024:ℚ) pw719.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((115/4096:ℚ):ℝ) ((29/1024:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw719 (B:=(115/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap105Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (81/4096:ℚ) pw128.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((81/4096:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011101100001010 : Fin 3 → ℚ := ![(353/2048:ℚ), (1253/4096:ℚ), (-16065205/16777216:ℚ)]

private def mixed_11000000000011101100001010 : ℚ := (-9:ℚ)

private def form_11000000000011101100001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011101100001010 mixed_11000000000011101100001010

private theorem check_11000000000011101100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011101100001010) (cross:=mixed_11000000000011101100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011101100001010) (ps:=profiles) box_11000000000011101100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt147 pt97 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap104Cap) (gy:=gap105Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) hp (by decide +kernel) hx hy)

private def box_11000000000011101100001011 : RayRectangle := box_1100000000001110110000101.half true true

private theorem check_11000000000011101100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101100001011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101100001011) (main:=2) ![⟨(34967134417,34967134421),
    (1236903599203,1236903599254),
    (1243183963638,1243183963688)⟩,⟨(20121394974,20121394978),
    (1007620652994,1007620653040),
    (1014878911689,1014878911734)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9248497063022,9248497063029),
    (9714326826874,9714326826882),
    (9717242122932,9717242122940)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110110000101 :=
  adaptiveCornerCheck_split box_1100000000001110110000101 true check_11000000000011101100001010 check_11000000000011101100001011

private theorem check_110000000000111011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111011000010 :=
  adaptiveCornerCheck_split box_110000000000111011000010 false check_1100000000001110110000100 check_1100000000001110110000101

private def box_110000000000111011000011 : RayRectangle := box_11000000000011101100001.half true true

private theorem check_110000000000111011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111011000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111011000011) (main:=2) ![⟨(34727518043,34727518047),
    (1230600527501,1230600527551),
    (1243183963638,1243183963688)⟩,⟨(20711509659,20711509663),
    (1014878911689,1014878911734),
    (1029286115898,1029286115944)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9244737785927,9244737785934),
    (9711410909941,9711410909949),
    (9717242122932,9717242122940)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101100001 :=
  adaptiveCornerCheck_split box_11000000000011101100001 true check_110000000000111011000010 check_110000000000111011000011

private theorem check_1100000000001110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110110000 :=
  adaptiveCornerCheck_split box_1100000000001110110000 false check_11000000000011101100000 check_11000000000011101100001

private def box_1100000000001110110001 : RayRectangle := box_110000000000111011000.half false true

private theorem check_1100000000001110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110110001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001110110001) (main:=2) ![⟨(36174307904,36174307909),
    (1243183963638,1243183963688),
    (1268083794387,1268083794438)⟩,⟨(20317400086,20317400090),
    (1000325106974,1000325107019),
    (1029286115898,1029286115944)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9705577211643,9705577211652),
    (9717242122932,9717242122940)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111011000 :=
  adaptiveCornerCheck_split box_110000000000111011000 false check_1100000000001110110000 check_1100000000001110110001

private def box_110000000000111011001 : RayRectangle := box_11000000000011101100.half true true

private theorem check_110000000000111011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111011001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111011001) (main:=2) ![⟨(35207358344,35207358348),
    (1217925126736,1217925126785),
    (1268083794387,1268083794438)⟩,⟨(21910507968,21910507972),
    (1029286115898,1029286115944),
    (1057680111100,1057680111146)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9229706319171,9229706319179),
    (9699741024425,9699741024433),
    (9717242122932,9717242122940)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101100 :=
  adaptiveCornerCheck_split box_11000000000011101100 true check_110000000000111011000 check_110000000000111011001

private def box_11000000000011101101 : RayRectangle := box_1100000000001110110.half false true

private theorem check_11000000000011101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011101101) (main:=2) ![(1847/524288:ℚ), (965/524288:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1199/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110110 :=
  adaptiveCornerCheck_split box_1100000000001110110 false check_11000000000011101100 check_11000000000011101101

private def box_1100000000001110111 : RayRectangle := box_110000000000111011.half true true

private theorem check_1100000000001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001110111) (main:=2) ![(827/262144:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111011 :=
  adaptiveCornerCheck_split box_110000000000111011 true check_1100000000001110110 check_1100000000001110111

private theorem check_11000000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101 :=
  adaptiveCornerCheck_split box_11000000000011101 true check_110000000000111010 check_110000000000111011

private theorem check_1100000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110 :=
  adaptiveCornerCheck_split box_1100000000001110 false check_11000000000011100 check_11000000000011101

private def box_1100000000001111 : RayRectangle := box_110000000000111.half true true

private def box_11000000000011110 : RayRectangle := box_1100000000001111.half false false

private def box_110000000000111100 : RayRectangle := box_11000000000011110.half true false

private def box_1100000000001111000 : RayRectangle := box_110000000000111100.half false false

private def box_11000000000011110000 : RayRectangle := box_1100000000001111000.half true false

private def box_110000000000111100000 : RayRectangle := box_11000000000011110000.half false false

private def box_1100000000001111000000 : RayRectangle := box_110000000000111100000.half true false

private def pw720 := cornerPower qLo qHi (16767961/16777216:ℚ) (9991258108002,9991258108005) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (418855/16777216:ℚ) (28830357943,28830357947) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (402471/16777216:ℚ) (27063505081,27063505085) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (15965145/16777216:ℚ) (9243762264947,9243762264955) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw52,pw179,![pw720,pw721,pw722,pw723]⟩

private def pw724 := cornerPower qLo qHi (820405/33554432:ℚ) (27892132098,27892132102) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (31914827/33554432:ℚ) (9236668167829,9236668167837) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw179,pw179,![pw672,pw724,pw724,pw725]⟩

private def shift_1100000000001111000000 : Fin 3 → ℚ := ![(-1899/4096:ℚ), (-4705/16384:ℚ), (-15816161/16777216:ℚ)]

private def mixed_1100000000001111000000 : ℚ := (267/16:ℚ)

private def form_1100000000001111000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001111000000 mixed_1100000000001111000000

private theorem check_1100000000001111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001111000000) (cross:=mixed_1100000000001111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001111000000) (ps:=profiles) box_1100000000001111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt149 pt39 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw33,pw34] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000000001111000001 : RayRectangle := box_110000000000111100000.half true true

private theorem check_1100000000001111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001111000001) (main:=2) ![(323/131072:ℚ), (2759/1048576:ℚ), (1:ℚ)] ![(367/131072:ℚ), (781/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111100000 :=
  adaptiveCornerCheck_split box_110000000000111100000 true check_1100000000001111000000 check_1100000000001111000001

private def box_110000000000111100001 : RayRectangle := box_11000000000011110000.half false true

private theorem check_110000000000111100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111100001) (main:=2) ![(2759/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(781/262144:ℚ), (781/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011110000 :=
  adaptiveCornerCheck_split box_11000000000011110000 false check_110000000000111100000 check_110000000000111100001

private def box_11000000000011110001 : RayRectangle := box_1100000000001111000.half true true

private theorem check_11000000000011110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011110001) (main:=2) ![(323/131072:ℚ), (1469/524288:ℚ), (1:ℚ)] ![(781/262144:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111000 :=
  adaptiveCornerCheck_split box_1100000000001111000 true check_11000000000011110000 check_11000000000011110001

private def box_1100000000001111001 : RayRectangle := box_110000000000111100.half false true

private theorem check_1100000000001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000001111001) (main:=2) ![(1469/524288:ℚ), (323/131072:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111100 :=
  adaptiveCornerCheck_split box_110000000000111100 false check_1100000000001111000 check_1100000000001111001

private def box_110000000000111101 : RayRectangle := box_11000000000011110.half true true

private theorem check_110000000000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000000111101) (main:=2) ![(323/131072:ℚ), (827/262144:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011110 :=
  adaptiveCornerCheck_split box_11000000000011110 true check_110000000000111100 check_110000000000111101

private def box_11000000000011111 : RayRectangle := box_1100000000001111.half false true

private theorem check_11000000000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000011111) (main:=2) ![(827/262144:ℚ), (323/131072:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111 :=
  adaptiveCornerCheck_split box_1100000000001111 false check_11000000000011110 check_11000000000011111

private theorem check_110000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111 :=
  adaptiveCornerCheck_split box_110000000000111 true check_1100000000001110 check_1100000000001111

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_split box_11000000000011 false check_110000000000110 check_110000000000111

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def box_110000000001000 : RayRectangle := box_11000000000100.half true false

private def box_1100000000010000 : RayRectangle := box_110000000001000.half false false

private def pw726 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (33314279/33554432:ℚ) (9886800074638,9886800074642) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (1813017/33554432:ℚ) (98016890422,98016890428) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (240153/33554432:ℚ) (3979608714,3979608717) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (31741415/33554432:ℚ) (9157248196590,9157248196598) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw0,pw726,![pw727,pw728,pw729,pw730]⟩

private def pw731 := cornerPower qLo qHi (33227469/33554432:ℚ) (9845997944145,9845997944149) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (1375539/33554432:ℚ) (63272938351,63272938356) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (458035/33554432:ℚ) (11073393590,11073393593) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (32047821/33554432:ℚ) (9297748667982,9297748667989) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw31,pw18,![pw731,pw732,pw733,pw734]⟩

private def pw735 := cornerPower qLo qHi (16703495/16777216:ℚ) (9930444502629,9930444502632) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (860153/16777216:ℚ) (90192378952,90192378958) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (139257/16777216:ℚ) (5033232562,5033232566) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (15851527/16777216:ℚ) (9139713669900,9139713669909) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw31,pw726,![pw735,pw736,pw737,pw738]⟩

private def gap106Cap : ℚ := 4*(pw71.cert.values.hi)

private theorem gap106 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_uniform pw71 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap107Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw33.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010000 : Fin 3 → ℚ := ![(-36721/16384:ℚ), (1335/8192:ℚ), (-15878791/16777216:ℚ)]

private def mixed_1100000000010000 : ℚ := (39903/1024:ℚ)

private def form_1100000000010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010000 mixed_1100000000010000

private theorem check_1100000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010000) (cross:=mixed_1100000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010000) (ps:=profiles) box_1100000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt151 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap106Cap) (gy:=gap107Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) hp (by decide +kernel) hx hy)

private def box_1100000000010001 : RayRectangle := box_110000000001000.half false true

private def pw739 := cornerPower qLo qHi (4187189/4194304:ℚ) (9973126860162,9973126860166) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (203723/4194304:ℚ) (82786936258,82786936263) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (39883/4194304:ℚ) (6243218896,6243218899) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (3957813/4194304:ℚ) (9121192056662,9121192056670) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw15,pw726,![pw739,pw740,pw741,pw742]⟩

private def pw743 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap108Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw743.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw743 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010001 : Fin 3 → ℚ := ![(-49625/65536:ℚ), (37205/131072:ℚ), (-7988025/8388608:ℚ)]

private def mixed_1100000000010001 : ℚ := (8213/1024:ℚ)

private def form_1100000000010001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010001 mixed_1100000000010001

private theorem check_1100000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010001) (cross:=mixed_1100000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010001) (ps:=profiles) box_1100000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt153 pt6 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap108Cap) (gy:=gap107Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) hp (by decide +kernel) hx hy)

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_split box_110000000001000 false check_1100000000010000 check_1100000000010001

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000001001) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def box_1100000000010100 : RayRectangle := box_110000000001010.half true false

private def box_11000000000101000 : RayRectangle := box_1100000000010100.half false false

private def pw744 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (2088487/2097152:ℚ) (9934591799867,9934591799871) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (90585/2097152:ℚ) (68738805722,68738805728) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (25049/2097152:ℚ) (8961309395,8961309398) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (1990183/2097152:ℚ) (9203708840274,9203708840282) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw15,pw744,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower qLo qHi (33406495/33554432:ℚ) (9930211289148,9930211289152) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (1196513/33554432:ℚ) (50727075778,50727075783) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (541153/33554432:ℚ) (14423343552,14423343556) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (31964703/33554432:ℚ) (9259557434356,9259557434363) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw61,pw18,![pw749,pw750,pw751,pw752]⟩

private def pw753 := cornerPower qLo qHi (16750057/16777216:ℚ) (9974354737383,9974354737386) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (682519/16777216:ℚ) (62509062245,62509062250) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (223767/16777216:ℚ) (10673724663,10673724666) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (15898089/16777216:ℚ) (9182301440610,9182301440618) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw61,pw744,![pw753,pw754,pw755,pw756]⟩

private def gap109Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw33.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000101000 : Fin 3 → ℚ := ![(1369/65536:ℚ), (24773/65536:ℚ), (-8031151/8388608:ℚ)]

private def mixed_11000000000101000 : ℚ := (-4031/512:ℚ)

private def form_11000000000101000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000101000 mixed_11000000000101000

private theorem check_11000000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000101000) (cross:=mixed_11000000000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000101000) (ps:=profiles) box_11000000000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap6Cap) (gy:=gap109Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) hp (by decide +kernel) hx hy)

private def box_11000000000101001 : RayRectangle := box_1100000000010100.half false true

private def box_110000000001010010 : RayRectangle := box_11000000000101001.half true false

private def pw757 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (33454287/33554432:ℚ) (9952737255018,9952737255022) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (1279793/33554432:ℚ) (56435982660,56435982665) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (493361/33554432:ℚ) (12457226910,12457226914) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (31881423/33554432:ℚ) (9221349982345,9221349982353) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw61,pw757,![pw758,pw759,pw760,pw761]⟩

private def pw762 := cornerPower qLo qHi (4191817/4194304:ℚ) (9990603642289,9990603642292) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (149943/4194304:ℚ) (50930896754,50930896758) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (68023/4194304:ℚ) (14551594662,14551594665) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (3978825/4194304:ℚ) (9198061911482,9198061911490) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw3,pw757,![pw762,pw763,pw764,pw765]⟩

private def gap110Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw33.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001010010 : Fin 3 → ℚ := ![(3395/65536:ℚ), (5945/16384:ℚ), (-2007565/2097152:ℚ)]

private def mixed_110000000001010010 : ℚ := (-503/64:ℚ)

private def form_110000000001010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000001010010 mixed_110000000001010010

private theorem check_110000000001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001010010) (cross:=mixed_110000000001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001010010) (ps:=profiles) box_110000000001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt158 pt7 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw33,pw34] (by decide +kernel) (gx:=gap7Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_110000000001010011 : RayRectangle := box_11000000000101001.half true true

private theorem check_110000000001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000001010011) (main:=2) ![(213/262144:ℚ), (4945/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101001 :=
  adaptiveCornerCheck_split box_11000000000101001 true check_110000000001010010 check_110000000001010011

private theorem check_1100000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010100 :=
  adaptiveCornerCheck_split box_1100000000010100 false check_11000000000101000 check_11000000000101001

private def box_1100000000010101 : RayRectangle := box_110000000001010.half true true

private theorem check_1100000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000010101) (main:=2) ![(445/1048576:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010 :=
  adaptiveCornerCheck_split box_110000000001010 true check_1100000000010100 check_1100000000010101

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private theorem check_110000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000001011) (main:=2) ![(445/1048576:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private theorem check_11000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000110) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9535302314482,9535302314493),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_11000000000111 : RayRectangle := box_1100000000011.half true true

private theorem check_11000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000000111) (main:=2) ![(1351/1048576:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_split box_1100000000011 true check_11000000000110 check_11000000000111

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1/32:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000000000.horizontal.Contains x := hx
  have hY : box_11000000000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000000000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin1P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin1P1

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

private def box_1100000000100101 : RayRectangle := ⟨⟨(5/128:ℚ),(3/64:ℚ)⟩,⟨(1/128:ℚ),(1/64:ℚ)⟩⟩

private def box_11000000001001010 : RayRectangle := box_1100000000100101.half true false

private def box_110000000010010100 : RayRectangle := box_11000000001001010.half false false

private def box_1100000000100101000 : RayRectangle := box_110000000010010100.half true false

private def box_11000000001001010000 : RayRectangle := box_1100000000100101000.half false false

private def box_110000000010010100000 : RayRectangle := box_11000000001001010000.half true false

private def pw0 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (4187605/4194304:ℚ) (9974697344902,9974697344905) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (39467/4194304:ℚ) (6140321543,6140321547) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (170539/4194304:ℚ) (62456377329,62456377334) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3990997/4194304:ℚ) (9242700522830,9242700522838) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (9/1024:ℚ) (5510944619,5510944623) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33519951/33554432:ℚ) (9983717601346,9983717601349) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (329393/33554432:ℚ) (6566576243,6566576247) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1345201/33554432:ℚ) (61075423849,61075423854) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (31914319/33554432:ℚ) (9236435142286,9236435142294) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (21/512:ℚ) (63325220020,63325220025) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16763103/16777216:ℚ) (9986670570567,9986670570571) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (145185/16777216:ℚ) (5377027905,5377027908) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (702241/16777216:ℚ) (65396009174,65396009179) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (15943903/16777216:ℚ) (9224276331037,9224276331045) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (2096605/2097152:ℚ) (9995866258878,9995866258881) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (18979/2097152:ℚ) (5772400292,5772400295) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (86563/2097152:ℚ) (63964675185,63964675190) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (1992157/2097152:ℚ) (9218181953293,9218181953302) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (21/512:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((21/512:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (9/1024:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((9/1024:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw24 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_110000000010010100000 : Fin 3 → ℚ := ![(5153/16384:ℚ), (4533/16384:ℚ), (-2015187/2097152:ℚ)]

private def mixed_110000000010010100000 : ℚ := (-363/32:ℚ)

private def form_110000000010010100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010100000 mixed_110000000010010100000

private theorem check_110000000010010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010100000) (cross:=mixed_110000000010010100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010100000) (ps:=profiles) box_110000000010010100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_110000000010010100001 : RayRectangle := box_11000000001001010000.half true true

private def box_1100000000100101000010 : RayRectangle := box_110000000010010100001.half false false

private def pw28 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (524045/524288:ℚ) (9992654921080,9992654921083) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5363/524288:ℚ) (7009187347,7009187351) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (20723/524288:ℚ) (59718887715,59718887720) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (498445/524288:ℚ) (9230087865802,9230087865810) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw28,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (41/1024:ℚ) (60952200261,60952200266) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (33532903/33554432:ℚ) (9989832564100,9989832564103) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (316441/33554432:ℚ) (6162066501,6162066504) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1365017/33554432:ℚ) (62507538071,62507538076) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (31894503/33554432:ℚ) (9227347004469,9227347004477) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw33,pw6,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (33552009/33554432:ℚ) (9998855506470,9998855506473) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (330103/33554432:ℚ) (6589024137,6589024140) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1345911/33554432:ℚ) (61126524177,61126524182) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (31880841/33554432:ℚ) (9221083175809,9221083175817) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw33,pw28,![pw38,pw39,pw40,pw41]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (41/1024:ℚ) pw21.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((41/1024:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (1024/9:ℚ) (71341287245400,71341287249004) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (9/1024:ℚ) (5/512:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((9/1024:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(9/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100101000010 : Fin 3 → ℚ := ![(5025/16384:ℚ), (4535/16384:ℚ), (-8059007/8388608:ℚ)]

private def mixed_1100000000100101000010 : ℚ := (-177/16:ℚ)

private def form_1100000000100101000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100101000010 mixed_1100000000100101000010

private theorem check_1100000000100101000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100101000010) (cross:=mixed_1100000000100101000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100101000010) (ps:=profiles) box_1100000000100101000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1100000000100101000011 : RayRectangle := box_110000000010010100001.half false true

private def box_11000000001001010000110 : RayRectangle := box_1100000000100101000011.half true false

private def box_110000000010010100001100 : RayRectangle := box_11000000001001010000110.half false false

private def pw43 := cornerPower qLo qHi (19/2048:ℚ) (6004027920,6004027923) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33542479/33554432:ℚ) (9994354521394,9994354521397) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (323249/33554432:ℚ) (6373507107,6373507110) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1355441/33554432:ℚ) (61813945273,61813945278) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (31887695/33554432:ℚ) (9224225439075,9224225439084) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw33,pw43,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (83/2048:ℚ) (62134528979,62134528984) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (16769657/16777216:ℚ) (9992859868615,9992859868618) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (155015/16777216:ℚ) (5965373009,5965373013) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (687495/16777216:ℚ) (63232917554,63232917559) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (15942265/16777216:ℚ) (9222774374035,9222774374043) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw48,pw6,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (33548935/33554432:ℚ) (9997403585494,9997403585497) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (316793/33554432:ℚ) (6172934173,6172934177) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1365369/33554432:ℚ) (62533087943,62533087948) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31877767/33554432:ℚ) (9219674007795,9219674007803) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw48,pw43,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (1024/41:ℚ) (38020829472121,38020829473428) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (41/1024:ℚ) (83/2048:ℚ) pw58.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((41/1024:ℚ):ℝ) ((83/2048:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(41/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := cornerBlendUpper qHi (9/1024:ℚ) (19/2048:ℚ) pw42.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((9/1024:ℚ):ℝ) ((19/2048:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(9/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010100001100 : Fin 3 → ℚ := ![(2591/8192:ℚ), (1153/4096:ℚ), (-16124037/16777216:ℚ)]

private def mixed_110000000010010100001100 : ℚ := (-45/4:ℚ)

private def form_110000000010010100001100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010100001100 mixed_110000000010010100001100

private theorem check_110000000010010100001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010100001100) (cross:=mixed_110000000010010100001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010100001100) (ps:=profiles) box_110000000010010100001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_110000000010010100001101 : RayRectangle := box_11000000001001010000110.half false true

private theorem check_110000000010010100001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100001101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010010100001101) (main:=2) ![⟨(62728831817,62728831822),
    (1533150787373,1533150787429),
    (1543929173848,1543929173904)⟩,⟨(5755537256,5755537259),
    (627023032429,627023032463),
    (647171009656,647171009692)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9222193971610,9222193971618),
    (9702659429376,9702659429384),
    (9708494371681,9708494371689)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010000110 :=
  adaptiveCornerCheck_split box_11000000001001010000110 false check_110000000010010100001100 check_110000000010010100001101

private def box_11000000001001010000111 : RayRectangle := box_1100000000100101000011.half true true

private theorem check_11000000001001010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010000111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001010000111) (main:=2) ![⟨(62134528979,62134528984),
    (1522318367535,1522318367590),
    (1543929173848,1543929173904)⟩,⟨(6256373699,6256373702),
    (647171009656,647171009692),
    (666883404649,666883404685)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9218438644494,9218438644503),
    (9699741024425,9699741024433),
    (9708494371681,9708494371689)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100101000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101000011 :=
  adaptiveCornerCheck_split box_1100000000100101000011 true check_11000000001001010000110 check_11000000001001010000111

private theorem check_110000000010010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100001 :=
  adaptiveCornerCheck_split box_110000000010010100001 false check_1100000000100101000010 check_1100000000100101000011

private theorem check_11000000001001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010000 :=
  adaptiveCornerCheck_split box_11000000001001010000 true check_110000000010010100000 check_110000000010010100001

private def box_11000000001001010001 : RayRectangle := box_1100000000100101000.half false true

private def box_110000000010010100010 : RayRectangle := box_11000000001001010001.half true false

private def box_1100000000100101000100 : RayRectangle := box_110000000010010100010.half false false

private def box_11000000001001010001000 : RayRectangle := box_1100000000100101000100.half true false

private def pw59 := cornerPower qLo qHi (17/2048:ℚ) (5033633571,5033633574) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (33535967/33554432:ℚ) (9991279357154,9991279357157) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (296993/33554432:ℚ) (5572706313,5572706316) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1394721/33554432:ℚ) (64677116884,64677116890) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (31881183/33554432:ℚ) (9221239958686,9221239958694) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw11,pw59,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (43/1024:ℚ) (65731523907,65731523912) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33538621/33554432:ℚ) (9992532614419,9992532614422) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (277955/33554432:ℚ) (5017230511,5017230514) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1424835/33554432:ℚ) (66904406297,66904406302) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (31867453/33554432:ℚ) (9214946495248,9214946495256) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw64,pw1,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (33548475/33554432:ℚ) (9997186323597,9997186323600) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (284485/33554432:ℚ) (5205329356,5205329359) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1414981/33554432:ℚ) (66172523591,66172523596) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (31860923/33554432:ℚ) (9211953875022,9211953875031) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw64,pw59,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower (2-qHi) (2-qLo) (512/21:ℚ) (37642463667189,37642463668473) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (21/512:ℚ) (43/1024:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((21/512:ℚ):ℝ) ((43/1024:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(21/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (17/2048:ℚ) pw23.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((17/2048:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001010001000 : Fin 3 → ℚ := ![(5457/16384:ℚ), (2337/8192:ℚ), (-2016735/2097152:ℚ)]

private def mixed_11000000001001010001000 : ℚ := (-93/8:ℚ)

private def form_11000000001001010001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001010001000 mixed_11000000001001010001000

private theorem check_11000000001001010001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001010001000) (cross:=mixed_11000000001001010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001010001000) (ps:=profiles) box_11000000001001010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11000000001001010001001 : RayRectangle := box_1100000000100101000100.half true true

private theorem check_11000000001001010001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001010001001) (main:=2) ![⟨(64524231919,64524231925),
    (1543929173848,1543929173904),
    (1565327453077,1565327453133)⟩,⟨(5270294599,5270294602),
    (606404797413,606404797447),
    (627023032429,627023032463)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9218438644494,9218438644503),
    (9699741024425,9699741024433),
    (9708494371681,9708494371689)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100101000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101000100 :=
  adaptiveCornerCheck_split box_1100000000100101000100 true check_11000000001001010001000 check_11000000001001010001001

private def box_1100000000100101000101 : RayRectangle := box_110000000010010100010.half false true

private theorem check_1100000000100101000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101000101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100101000101) (main:=2) ![(6571/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(7185/1048576:ℚ), (583/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100010 :=
  adaptiveCornerCheck_split box_110000000010010100010 false check_1100000000100101000100 check_1100000000100101000101

private def box_110000000010010100011 : RayRectangle := box_11000000001001010001.half true true

private theorem check_110000000010010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010100011) (main:=2) ![(791/131072:ℚ), (269/524288:ℚ), (1:ℚ)] ![(7185/1048576:ℚ), (689/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010001 :=
  adaptiveCornerCheck_split box_11000000001001010001 true check_110000000010010100010 check_110000000010010100011

private theorem check_1100000000100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101000 :=
  adaptiveCornerCheck_split box_1100000000100101000 false check_11000000001001010000 check_11000000001001010001

private def box_1100000000100101001 : RayRectangle := box_110000000010010100.half true true

private def box_11000000001001010010 : RayRectangle := box_1100000000100101001.half false false

private def box_110000000010010100100 : RayRectangle := box_11000000001001010010.half true false

private def box_1100000000100101001000 : RayRectangle := box_110000000010010100100.half false false

private def box_11000000001001010010000 : RayRectangle := box_1100000000100101001000.half true false

private def box_110000000010010100100000 : RayRectangle := box_11000000001001010010000.half false false

private def box_1100000000100101001000000 : RayRectangle := box_110000000010010100100000.half true false

private def pw74 := cornerPower qLo qHi (41/4096:ℚ) (6772466694,6772466698) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1048237/1048576:ℚ) (9994876370626,9994876370629) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (10835/1048576:ℚ) (7122417602,7122417605) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (41299/1048576:ℚ) (59383525264,59383525269) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (996781/1048576:ℚ) (9228488343882,9228488343890) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (81/2048:ℚ) (59778276043,59778276048) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (16772733/16777216:ℚ) (9995765190384,9995765190387) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (168323/16777216:ℚ) (6797219564,6797219567) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (668035/16777216:ℚ) (60419652013,60419652018) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15945341/16777216:ℚ) (9225594973312,9225594973320) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw79,pw28,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (2096887/2097152:ℚ) (9997997286131,9997997286134) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (21257/2097152:ℚ) (6908471957,6908471961) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (83209/2097152:ℚ) (60081266351,60081266356) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1992951/2097152:ℚ) (9224005825401,9224005825409) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw79,pw74,![pw84,pw85,pw86,pw87]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (81/2048:ℚ) pw21.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((81/2048:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (41/4096:ℚ) pw89.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((41/4096:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100101001000000 : Fin 3 → ℚ := ![(1243/4096:ℚ), (9/32:ℚ), (-503657/524288:ℚ)]

private def mixed_1100000000100101001000000 : ℚ := (-11:ℚ)

private def form_1100000000100101001000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100101001000000 mixed_1100000000100101001000000

private theorem check_1100000000100101001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100101001000000) (cross:=mixed_1100000000100101001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100101001000000) (ps:=profiles) box_1100000000100101001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw27] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1100000000100101001000001 : RayRectangle := box_110000000010010100100000.half true true

private theorem check_1100000000100101001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101001000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100101001000001) (main:=2) ![⟨(59194479002,59194479007),
    (1500487660462,1500487660517),
    (1511430979493,1511430979548)⟩,⟨(6903836552,6903836555),
    (676585941125,676585941161),
    (686190743931,686190743968)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9227828020634,9227828020642),
    (9705577211643,9705577211652),
    (9709952718505,9709952718513)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100100000 :=
  adaptiveCornerCheck_split box_110000000010010100100000 true check_1100000000100101001000000 check_1100000000100101001000001

private def box_110000000010010100100001 : RayRectangle := box_11000000001001010010000.half false true

private theorem check_110000000010010100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010100100001) (main:=2) ![(5971/1048576:ℚ), (159/262144:ℚ), (1:ℚ)] ![(6425/1048576:ℚ), (93/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010010000 :=
  adaptiveCornerCheck_split box_11000000001001010010000 false check_110000000010010100100000 check_110000000010010100100001

private def box_11000000001001010010001 : RayRectangle := box_1100000000100101001000.half true true

private theorem check_11000000001001010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010010001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001010010001) (main:=2) ![(5853/1048576:ℚ), (43/65536:ℚ), (1:ℚ)] ![(6425/1048576:ℚ), (801/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100101001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101001000 :=
  adaptiveCornerCheck_split box_1100000000100101001000 true check_11000000001001010010000 check_11000000001001010010001

private def box_1100000000100101001001 : RayRectangle := box_110000000010010100100.half false true

private theorem check_1100000000100101001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101001001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000000100101001001) (main:=2) ![(6089/1048576:ℚ), (159/262144:ℚ), (1:ℚ)] ![(6675/1048576:ℚ), (801/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100100 :=
  adaptiveCornerCheck_split box_110000000010010100100 false check_1100000000100101001000 check_1100000000100101001001

private def box_110000000010010100101 : RayRectangle := box_11000000001001010010.half true true

private theorem check_110000000010010100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010100101) (main:=2) ![(5853/1048576:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(6675/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010010 :=
  adaptiveCornerCheck_split box_11000000001001010010 true check_110000000010010100100 check_110000000010010100101

private def box_11000000001001010011 : RayRectangle := box_1100000000100101001.half false true

private theorem check_11000000001001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001010011) (main:=2) ![(791/131072:ℚ), (159/262144:ℚ), (1:ℚ)] ![(7185/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101001 :=
  adaptiveCornerCheck_split box_1100000000100101001 false check_11000000001001010010 check_11000000001001010011

private theorem check_110000000010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100 :=
  adaptiveCornerCheck_split box_110000000010010100 true check_1100000000100101000 check_1100000000100101001

private def box_110000000010010101 : RayRectangle := box_11000000001001010.half false true

private theorem check_110000000010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010010101) (main:=2) ![(6817/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010 :=
  adaptiveCornerCheck_split box_11000000001001010 false check_110000000010010100 check_110000000010010101

private def box_11000000001001011 : RayRectangle := box_1100000000100101.half true true

private theorem check_11000000001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000000001001011) (main:=2) ![(5853/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101 :=
  adaptiveCornerCheck_split box_1100000000100101 true check_11000000001001010 check_11000000001001011

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((5/128:ℚ):ℝ)≤x ∧ x≤((3/64:ℚ):ℝ)) (hy : ((1/128:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_1100000000100101.horizontal.Contains x := hx
  have hY : box_1100000000100101.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1100000000100101 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin1P1
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG1RationalPack480Bin1Verified (x y : ℝ) (hr : ((((0:ℚ):ℝ)≤x ∧ x≤((1/32:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ))) ∨
      ((((5/128:ℚ):ℝ)≤x ∧ x≤((3/64:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (HlawkaHighG1RationalPack480Bin1P0.weights j i:ℝ))
      (fun k => (HlawkaHighG1RationalPack480Bin1P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr
  · exact HlawkaHighG1RationalPack480Bin1P0.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin1P1.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((0:ℚ):ℝ)≤x ∧ x≤((1/32:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ))) ∨
      ((((5/128:ℚ):ℝ)≤x ∧ x≤((3/64:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG1RationalPack480Bin1Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
