-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:15:19.239827+00:00
-- url     : https://prove2.me/submissions/d473b4af-754c-46af-9aa0-155ffd59f1c9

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private def box_0010010000 : RayRectangle := ⟨⟨(-3/4:ℚ),(-11/16:ℚ)⟩,⟨(0:ℚ),(1/16:ℚ)⟩⟩

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private def box_001001000000 : RayRectangle := box_00100100000.half true false

private def box_0010010000000 : RayRectangle := box_001001000000.half false false

private def box_00100100000000 : RayRectangle := box_0010010000000.half true false

private def box_001001000000000 : RayRectangle := box_00100100000000.half true false

private def box_0010010000000000 : RayRectangle := box_001001000000000.half false false

private theorem check_0010010000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000000000) (main:=1) ![⟨(6234031151745,6234031151768),
    (8451144436577,8451144436606),
    (8347703019937,8347703019968)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(508052633,508052636),
    (0,0),
    (390184423104,390184423130)⟩,⟨(1152668208101,1152668208121),
    (4604886430369,4604886430437),
    (4403689351220,4403689351289)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000000001 : RayRectangle := box_001001000000000.half false true

private def box_00100100000000010 : RayRectangle := box_0010010000000001.half true false

private def box_001001000000000100 : RayRectangle := box_00100100000000010.half false false

private theorem check_001001000000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000000100 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000000100) (main:=1) ![⟨(6078742072262,6078742072285),
    (8347703019937,8347703019968),
    (8295639958026,8295639958057)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(169350877,169350880),
    (0,0),
    (260122948735,260122948755)⟩,⟨(1244624367134,1244624367155),
    (4683635521618,4683635521686),
    (4585049589019,4585049589087)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000000000101 : RayRectangle := box_00100100000000010.half false true

private def box_0010010000000001010 : RayRectangle := box_001001000000000101.half true false

private def pw0 := cornerPower qLo qHi (93/128:ℚ) (6027300907003,6027300907026) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (25181/16777216:ℚ) (334676725,334676728) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (16752035/16777216:ℚ) (9976221670668,9976221670672) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (12214877/16777216:ℚ) (6047047137784,6047047137808) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4562339/16777216:ℚ) (1269557694089,1269557694109) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (60969/33554432:ℚ) (453092707,453092710) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33526231/33554432:ℚ) (9986682373649,9986682373652) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (24407593/33554432:ℚ) (6038355185187,6038355185210) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (9114071/33554432:ℚ) (1267219402068,1267219402089) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (103497/33554432:ℚ) (1048192570,1048192573) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33450935/33554432:ℚ) (9951156731237,9951156731241) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (24220745/33554432:ℚ) (5965253629324,5965253629348) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (9333687/33554432:ℚ) (1315956805230,1315956805251) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (58121/16777216:ℚ) (1260024982,1260024985) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (16735479/16777216:ℚ) (9960599284955,9960599284959) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (12100361/16777216:ℚ) (5957439429333,5957439429357) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4660471/16777216:ℚ) (1313109895365,1313109895386) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-93/128:ℚ) (-23/32:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-93/128:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw22.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/1024:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0010010000000001010 : Fin 3 → ℚ := ![(77937/131072:ℚ), (11785299/16777216:ℚ), (-193057/16384:ℚ)]

private def mixed_0010010000000001010 : ℚ := (-1069/64:ℚ)

private def form_0010010000000001010 : CornerBilinear := cornerBilinearOf 1 shift_0010010000000001010 mixed_0010010000000001010

private theorem check_0010010000000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000000001010) (cross:=mixed_0010010000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000000001010) (ps:=profiles) box_0010010000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0010010000000001011 : RayRectangle := box_001001000000000101.half true true

private def pw27 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (18029/8388608:ℚ) (591243789,591243793) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (8386963/8388608:ℚ) (9996892078197,9996892078200) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (6096493/8388608:ℚ) (6029879478449,6029879478473) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (2275731/8388608:ℚ) (1264763783047,1264763783068) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw27,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (129349/33554432:ℚ) (1492524328,1492524331) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (33490619/33554432:ℚ) (9969874340564,9969874340567) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (24181061/33554432:ℚ) (5949770182984,5949770183008) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (9307835/33554432:ℚ) (1310184497974,1310184497995) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw11,pw27,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower (2-qHi) (2-qLo) (1024:ℚ) (177577266337523,177577266350649) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/1024:ℚ) (1/512:ℚ) pw36.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/1024:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(1/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000000001011 : Fin 3 → ℚ := ![(77759/131072:ℚ), (11769285/16777216:ℚ), (-177043/16384:ℚ)]

private def mixed_0010010000000001011 : ℚ := (-245/16:ℚ)

private def form_0010010000000001011 : CornerBilinear := cornerBilinearOf 1 shift_0010010000000001011 mixed_0010010000000001011

private theorem check_0010010000000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000000001011) (cross:=mixed_0010010000000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000000001011) (ps:=profiles) box_0010010000000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_001001000000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000000101 :=
  adaptiveCornerCheck_split box_001001000000000101 true check_0010010000000001010 check_0010010000000001011

private theorem check_00100100000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000000010 :=
  adaptiveCornerCheck_split box_00100100000000010 false check_001001000000000100 check_001001000000000101

private def box_00100100000000011 : RayRectangle := box_0010010000000001.half true true

private def box_001001000000000110 : RayRectangle := box_00100100000000011.half false false

private theorem check_001001000000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000000110 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000000110) (main:=1) ![⟨(6078742072262,6078742072285),
    (8347703019937,8347703019968),
    (8295639958026,8295639958057)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(966065892,966065895),
    (260122948735,260122948755),
    (390184423104,390184423130)⟩,⟨(1230308130401,1230308130421),
    (4664036764773,4664036764841),
    (4565151667722,4565151667790)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000000000111 : RayRectangle := box_00100100000000011.half false true

private def box_0010010000000001110 : RayRectangle := box_001001000000000111.half false false

private theorem check_0010010000000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000001110 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000000001110) (main:=1) ![⟨(6001640874379,6001640874402),
    (8295639958026,8295639958057),
    (8269521322973,8269521323004)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(966065892,966065895),
    (260122948735,260122948755),
    (390184423104,390184423130)⟩,⟨(1273439763193,1273439763214),
    (4703176262341,4703176262409),
    (4644379400302,4644379400370)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000000001111 : RayRectangle := box_001001000000000111.half false true

private def box_00100100000000011110 : RayRectangle := box_0010010000000001111.half true false

private def pw37 := cornerPower qLo qHi (185/256:ℚ) (5976021268554,5976021268578) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (99645/33554432:ℚ) (987036422,987036425) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (33520323/33554432:ℚ) (9983893212563,9983893212566) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (24282429/33554432:ℚ) (5989350253095,5989350253119) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (9206467/33554432:ℚ) (1287641276109,1287641276130) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw37,pw27,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (3/1024:ℚ) (966065892,966065895) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (112265/33554432:ℚ) (1192385248,1192385251) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (33540471/33554432:ℚ) (9993406245545,9993406245549) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (24262281/33554432:ℚ) (5981475569791,5981475569815) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (9193847/33554432:ℚ) (1284844832620,1284844832641) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw37,pw42,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (71397/16777216:ℚ) (1745784444,1745784447) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (16754971/16777216:ℚ) (9978993049037,9978993049040) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (12080869/16777216:ℚ) (5942236334929,5942236334953) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4647195/16777216:ℚ) (1307186163896,1307186163917) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw11,pw42,![pw47,pw48,pw49,pw50]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-185/256:ℚ) (-23/32:ℚ) pw21.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-185/256:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (3/1024:ℚ) pw51.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((3/1024:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000000011110 : Fin 3 → ℚ := ![(18741/32768:ℚ), (11512821/16777216:ℚ), (-148861/16384:ℚ)]

private def mixed_00100100000000011110 : ℚ := (-825/64:ℚ)

private def form_00100100000000011110 : CornerBilinear := cornerBilinearOf 1 shift_00100100000000011110 mixed_00100100000000011110

private theorem check_00100100000000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000000011110) (cross:=mixed_00100100000000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000000011110) (ps:=profiles) box_00100100000000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt5 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00100100000000011111 : RayRectangle := box_0010010000000001111.half true true

private theorem check_00100100000000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000000011111 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000000011111) (main:=1) ![⟨(5950442134840,5950442134864),
    (8269521322973,8269521323004),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1233431116,1233431120),
    (329750491655,329750491678),
    (390184423104,390184423130)⟩,⟨(1298852360708,1298852360729),
    (4732379862277,4732379862344),
    (4683635521618,4683635521686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000001111 :=
  adaptiveCornerCheck_split box_0010010000000001111 true check_00100100000000011110 check_00100100000000011111

private theorem check_001001000000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000000111 :=
  adaptiveCornerCheck_split box_001001000000000111 false check_0010010000000001110 check_0010010000000001111

private theorem check_00100100000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000000011 :=
  adaptiveCornerCheck_split box_00100100000000011 false check_001001000000000110 check_001001000000000111

private theorem check_0010010000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000001 :=
  adaptiveCornerCheck_split box_0010010000000001 true check_00100100000000010 check_00100100000000011

private theorem check_001001000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000000 :=
  adaptiveCornerCheck_split box_001001000000000 false check_0010010000000000 check_0010010000000001

private def box_001001000000001 : RayRectangle := box_00100100000000.half true true

private theorem check_001001000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000001 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000001) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(1180684645939,1180684645959),
    (4722659568330,4722659568398),
    (4362664867607,4362664867675)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000000 :=
  adaptiveCornerCheck_split box_00100100000000 true check_001001000000000 check_001001000000001

private def box_00100100000001 : RayRectangle := box_0010010000000.half true true

private theorem check_00100100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000001) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(1138753302753,1138753302772),
    (4683635521618,4683635521686),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000000 :=
  adaptiveCornerCheck_split box_0010010000000 true check_00100100000000 check_00100100000001

private def box_0010010000001 : RayRectangle := box_001001000000.half false true

private def box_00100100000010 : RayRectangle := box_0010010000001.half true false

private def box_001001000000100 : RayRectangle := box_00100100000010.half false false

private def box_0010010000001000 : RayRectangle := box_001001000000100.half true false

private def box_00100100000010000 : RayRectangle := box_0010010000001000.half true false

private def pw52 := cornerPower qLo qHi (45/64:ℚ) (5722058739749,5722058739773) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (58337/8388608:ℚ) (3802365029,3802365032) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (8330271/8388608:ℚ) (9890001168435,9890001168438) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (5956577/8388608:ℚ) (5812017976856,5812017976880) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2432031/8388608:ℚ) (1405182413763,1405182413784) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw52,pw1,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (264351/33554432:ℚ) (4633638213,4633638217) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (33355617/33554432:ℚ) (9906251496228,9906251496232) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (23791775/33554432:ℚ) (5798672339517,5798672339541) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (9697121/33554432:ℚ) (1398091190861,1398091190883) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw27,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-45/64:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-45/64:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(45/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw6.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw6 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_00100100000010000 : Fin 3 → ℚ := ![(132293/262144:ℚ), (10700573/16777216:ℚ), (-115015/16384:ℚ)]

private def mixed_00100100000010000 : ℚ := (-5151/512:ℚ)

private def form_00100100000010000 : CornerBilinear := cornerBilinearOf 1 shift_00100100000010000 mixed_00100100000010000

private theorem check_00100100000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000010000) (cross:=mixed_00100100000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000010000) (ps:=profiles) box_00100100000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw63] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00100100000010001 : RayRectangle := box_0010010000001000.half true true

private def pw64 := cornerPower qLo qHi (78277/16777216:ℚ) (2019838019,2019838022) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (16764475/16777216:ℚ) (9987966107534,9987966107537) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (12071365/16777216:ℚ) (5934828740207,5934828740231) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (4640315/16777216:ℚ) (1304120208419,1304120208440) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw11,pw20,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (74041/8388608:ℚ) (5548072104,5548072107) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8347335/8388608:ℚ) (9922130159908,9922130159911) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (5939513/8388608:ℚ) (5785650666035,5785650666059) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2416327/8388608:ℚ) (1390828472683,1390828472705) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw52,pw20,![pw68,pw69,pw70,pw71]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw51.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000010001 : Fin 3 → ℚ := ![(65875/131072:ℚ), (2669237/4194304:ℚ), (-206405/32768:ℚ)]

private def mixed_00100100000010001 : ℚ := (-9:ℚ)

private def form_00100100000010001 : CornerBilinear := cornerBilinearOf 1 shift_00100100000010001 mixed_00100100000010001

private theorem check_00100100000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000010001) (cross:=mixed_00100100000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000010001) (ps:=profiles) box_00100100000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw63] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0010010000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001000 :=
  adaptiveCornerCheck_split box_0010010000001000 true check_00100100000010000 check_00100100000010001

private def box_0010010000001001 : RayRectangle := box_001001000000100.half true true

private def box_00100100000010010 : RayRectangle := box_0010010000001001.half false false

private def box_001001000000100100 : RayRectangle := box_00100100000010010.half true false

private def box_0010010000001001000 : RayRectangle := box_001001000000100100.half false false

private def box_00100100000010010000 : RayRectangle := box_0010010000001001000.half true false

private def pw72 := cornerPower qLo qHi (5/1024:ℚ) (2170844415,2170844418) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (170611/33554432:ℚ) (2314747243,2314747246) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (33547661/33554432:ℚ) (9996801868770,9996801868773) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (24124019/33554432:ℚ) (5927540220416,5927540220440) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (9266573/33554432:ℚ) (1300990821068,1300990821089) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw11,pw72,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (183/256:ℚ) (5873948022097,5873948022121) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (94737/16777216:ℚ) (2733297354,2733297357) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (16748015/16777216:ℚ) (9972427533048,9972427533051) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (12022289/16777216:ℚ) (5896632294747,5896632294771) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (4689391/16777216:ℚ) (1326048140703,1326048140724) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw77,pw20,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (204159/33554432:ℚ) (3076590053,3076590056) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33514113/33554432:ℚ) (9980961787542,9980961787545) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (24026495/33554432:ℚ) (5889605119058,5889605119081) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (9364097/33554432:ℚ) (1322758815483,1322758815504) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw77,pw72,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (256/183:ℚ) (11494970216376,11494970216420) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-183/256:ℚ) pw86.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-183/256:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(183/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (5/1024:ℚ) pw87.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((5/1024:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000010010000 : Fin 3 → ℚ := ![(4391/8192:ℚ), (5540909/8388608:ℚ), (-113225/16384:ℚ)]

private def mixed_00100100000010010000 : ℚ := (-157/16:ℚ)

private def form_00100100000010010000 : CornerBilinear := cornerBilinearOf 1 shift_00100100000010010000 mixed_00100100000010010000

private theorem check_00100100000010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000010010000) (cross:=mixed_00100100000010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000010010000) (ps:=profiles) box_00100100000010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00100100000010010001 : RayRectangle := box_0010010000001001000.half true true

private theorem check_00100100000010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010010001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000010010001) (main:=1) ![⟨(5899405465864,5899405465888),
    (8243344026051,8243344026083),
    (8217107615612,8217107615645)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2524844014,2524844017),
    (444588936432,444588936460),
    (494625737483,494625737513)⟩,⟨(1313456897743,1313456897764),
    (4751778084733,4751778084800),
    (4703176262341,4703176262409)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001001000 :=
  adaptiveCornerCheck_split box_0010010000001001000 true check_00100100000010010000 check_00100100000010010001

private def box_0010010000001001001 : RayRectangle := box_001001000000100100.half false true

private def pw88 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (219089/33554432:ℚ) (3440740906,3440740910) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (33531951/33554432:ℚ) (9989383054066,9989383054069) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (24008657/33554432:ℚ) (5882676182534,5882676182558) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (9349167/33554432:ℚ) (1319417704176,1319417704197) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw77,pw88,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (91/128:ℚ) (5823155146076,5823155146100) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (223815/33554432:ℚ) (3559117944,3559117947) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (33461689/33554432:ℚ) (9956227749342,9956227749345) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (23947847/33554432:ℚ) (5859077969897,5859077969921) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (9475513/33554432:ℚ) (1347790355456,1347790355477) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw93,pw20,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (63629/8388608:ℚ) (4363393073,4363393076) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8374131/8388608:ℚ) (9972660640075,9972660640078) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (5978253/8388608:ℚ) (5845575514157,5845575514181) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2361203/8388608:ℚ) (1340875562408,1340875562429) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw93,pw88,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (128/91:ℚ) (11521141639092,11521141639137) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-183/256:ℚ) (-91/128:ℚ) pw102.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-183/256:ℚ):ℝ) ((-91/128:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(91/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw87.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001001001 : Fin 3 → ℚ := ![(33367/65536:ℚ), (10760045/16777216:ℚ), (-195585/32768:ℚ)]

private def mixed_0010010000001001001 : ℚ := (-543/64:ℚ)

private def form_0010010000001001001 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001001001 mixed_0010010000001001001

private theorem check_0010010000001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001001001) (cross:=mixed_0010010000001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001001001) (ps:=profiles) box_0010010000001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_001001000000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000100100 :=
  adaptiveCornerCheck_split box_001001000000100100 false check_0010010000001001000 check_0010010000001001001

private def box_001001000000100101 : RayRectangle := box_00100100000010010.half true true

private def box_0010010000001001010 : RayRectangle := box_001001000000100101.half false false

private theorem check_0010010000001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000001001010) (main:=1) ![⟨(5899405465864,5899405465888),
    (8243344026051,8243344026083),
    (8217107615612,8217107615645)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3700293352,3700293355),
    (494625737483,494625737513),
    (585276634656,585276634690)⟩,⟨(1302497843378,1302497843399),
    (4742086011099,4742086011167),
    (4683635521618,4683635521686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000001001011 : RayRectangle := box_001001000000100101.half false true

private def box_00100100000010010110 : RayRectangle := box_0010010000001001011.half true false

private def pw103 := cornerPower qLo qHi (7/1024:ℚ) (3700293352,3700293355) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (234253/33554432:ℚ) (3825764680,3825764684) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (33549555/33554432:ℚ) (9997696419504,9997696419507) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (23991053/33554432:ℚ) (5875841092022,5875841092046) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (9334003/33554432:ℚ) (1316027420525,1316027420546) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw77,pw103,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (33773/4194304:ℚ) (4796732031,4796732035) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (4189203/4194304:ℚ) (9980730969018,9980730969021) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (2986989/4194304:ℚ) (5838951561135,5838951561159) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1178643/4194304:ℚ) (1337351716619,1337351716640) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw93,pw103,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (7/1024:ℚ) pw112.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((7/1024:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000010010110 : Fin 3 → ℚ := ![(33133/65536:ℚ), (5359681/8388608:ℚ), (-22753/4096:ℚ)]

private def mixed_00100100000010010110 : ℚ := (-63/8:ℚ)

private def form_00100100000010010110 : CornerBilinear := cornerBilinearOf 1 shift_00100100000010010110 mixed_00100100000010010110

private theorem check_00100100000010010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000010010110) (cross:=mixed_00100100000010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000010010110) (ps:=profiles) box_00100100000010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00100100000010010111 : RayRectangle := box_0010010000001001011.half true true

private def box_001001000000100101110 : RayRectangle := box_00100100000010010111.half false false

private theorem check_001001000000100101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000100101110 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000100101110) (main:=1) ![⟨(5861234542996,5861234543020),
    (8217107615612,8217107615645),
    (8203967100056,8203967100088)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4127876933,4127876937),
    (541300056326,541300056358),
    (585276634656,585276634690)⟩,⟨(1320781745093,1320781745114),
    (4751778084733,4751778084800),
    (4722659568330,4722659568398)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000000100101111 : RayRectangle := box_00100100000010010111.half false true

private def pw113 := cornerPower qLo qHi (365/512:ℚ) (5848531233438,5848531233462) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (126037/16777216:ℚ) (4297224493,4297224496) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (16765867/16777216:ℚ) (9989280593265,9989280593268) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (11971669/16777216:ℚ) (5857329580711,5857329580735) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (4690859/16777216:ℚ) (1326706143368,1326706143389) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw113,pw103,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (133853/16777216:ℚ) (4727191488,4727191492) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16774435/16777216:ℚ) (9997372885338,9997372885341) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (11963101/16777216:ℚ) (5850686760739,5850686760763) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4683043/16777216:ℚ) (1323204159390,1323204159411) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw113,pw61,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (286051/33554432:ℚ) (5250817448,5250817451) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33530525/33554432:ℚ) (9988709747330,9988709747333) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (23879011/33554432:ℚ) (5832407417889,5832407417913) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (9413277/33554432:ℚ) (1333786603350,1333786603371) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw93,pw61,![pw122,pw123,pw124,pw125]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-365/512:ℚ) (-91/128:ℚ) pw102.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-365/512:ℚ):ℝ) ((-91/128:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(91/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (1024/7:ℚ) (79184465382731,79184465386943) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/1024:ℚ) (1/128:ℚ) pw126.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/1024:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(7/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000100101111 : Fin 3 → ℚ := ![(16303/32768:ℚ), (10624841/16777216:ℚ), (-85023/16384:ℚ)]

private def mixed_001001000000100101111 : ℚ := (-235/32:ℚ)

private def form_001001000000100101111 : CornerBilinear := cornerBilinearOf 1 shift_001001000000100101111 mixed_001001000000100101111

private theorem check_001001000000100101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000100101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000100101111) (cross:=mixed_001001000000100101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000100101111) (ps:=profiles) box_001001000000100101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw26] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00100100000010010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010010111 :=
  adaptiveCornerCheck_split box_00100100000010010111 false check_001001000000100101110 check_001001000000100101111

private theorem check_0010010000001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001001011 :=
  adaptiveCornerCheck_split box_0010010000001001011 true check_00100100000010010110 check_00100100000010010111

private theorem check_001001000000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000100101 :=
  adaptiveCornerCheck_split box_001001000000100101 false check_0010010000001001010 check_0010010000001001011

private theorem check_00100100000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010010 :=
  adaptiveCornerCheck_split box_00100100000010010 true check_001001000000100100 check_001001000000100101

private def box_00100100000010011 : RayRectangle := box_0010010000001001.half false true

private def pw127 := cornerPower qLo qHi (45245/4194304:ℚ) (7624953591,7624953595) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (4181827/4194304:ℚ) (9952892388986,9952892388989) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (2961597/4194304:ℚ) (5760475947044,5760475947069) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1199939/4194304:ℚ) (1375851984885,1375851984907) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw52,pw61,![pw127,pw128,pw129,pw130]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-91/128:ℚ) (-45/64:ℚ) pw62.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-91/128:ℚ):ℝ) ((-45/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(45/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw87.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000010011 : Fin 3 → ℚ := ![(62283/131072:ℚ), (5177919/8388608:ℚ), (-80165/16384:ℚ)]

private def mixed_00100100000010011 : ℚ := (-445/64:ℚ)

private def form_00100100000010011 : CornerBilinear := cornerBilinearOf 1 shift_00100100000010011 mixed_00100100000010011

private theorem check_00100100000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000010011) (cross:=mixed_00100100000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000010011) (ps:=profiles) box_00100100000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt23 pt12 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0010010000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001001 :=
  adaptiveCornerCheck_split box_0010010000001001 false check_00100100000010010 check_00100100000010011

private theorem check_001001000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000100 :=
  adaptiveCornerCheck_split box_001001000000100 true check_0010010000001000 check_0010010000001001

private def box_001001000000101 : RayRectangle := box_00100100000010.half false true

private def pw131 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (191721/16777216:ℚ) (8354553452,8354553456) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (16585495/16777216:ℚ) (9819485335865,9819485335869) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (11726057/16777216:ℚ) (5668011466010,5668011466035) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (5051159/16777216:ℚ) (1491809305629,1491809305651) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw131,pw1,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (523951/33554432:ℚ) (13703448763,13703448766) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (33292625/33554432:ℚ) (9876616508731,9876616508735) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (23330479/33554432:ℚ) (5621488596717,5621488596742) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (9961809/33554432:ℚ) (1459057015915,1459057015937) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw131,pw61,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-45/64:ℚ) (-11/16:ℚ) pw140.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-45/64:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw20.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw20 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000101 : Fin 3 → ℚ := ![(56025/131072:ℚ), (4894819/8388608:ℚ), (-532905/131072:ℚ)]

private def mixed_001001000000101 : ℚ := (-11897/2048:ℚ)

private def form_001001000000101 : CornerBilinear := cornerBilinearOf 1 shift_001001000000101 mixed_001001000000101

private theorem check_001001000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000101) (cross:=mixed_001001000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000101) (ps:=profiles) box_001001000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00100100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000010 :=
  adaptiveCornerCheck_split box_00100100000010 false check_001001000000100 check_001001000000101

private def box_00100100000011 : RayRectangle := box_0010010000001.half true true

private def box_001001000000110 : RayRectangle := box_00100100000011.half false false

private def box_0010010000001100 : RayRectangle := box_001001000000110.half true false

private def box_00100100000011000 : RayRectangle := box_0010010000001100.half false false

private theorem check_00100100000011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011000 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000011000) (main:=1) ![⟨(5873948022097,5873948022121),
    (8243344026051,8243344026083),
    (8190811634042,8190811634075)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(1295210650370,1295210650391),
    (4761456152524,4761456152591),
    (4644379400302,4644379400370)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000011001 : RayRectangle := box_0010010000001100.half false true

private def box_001001000000110010 : RayRectangle := box_00100100000011001.half false false

private def box_0010010000001100100 : RayRectangle := box_001001000000110010.half true false

private def box_00100100000011001000 : RayRectangle := box_0010010000001100100.half false false

private def box_001001000000110010000 : RayRectangle := box_00100100000011001000.half true false

private def pw141 := cornerPower qLo qHi (9/1024:ℚ) (5510944619,5510944623) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (75527/8388608:ℚ) (5725590158,5725590161) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (8386809/8388608:ℚ) (9996601142067,9996601142070) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (5965575/8388608:ℚ) (5825939506850,5825939506875) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (2349305/8388608:ℚ) (1330182376377,1330182376398) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw93,pw141,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (363/512:ℚ) (5797819806384,5797819806408) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (304661/33554432:ℚ) (5802467558,5802467561) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (33511915/33554432:ℚ) (9979924299710,9979924299713) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (23832085/33554432:ℚ) (5814251664042,5814251664066) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (9460203/33554432:ℚ) (1344340439910,1344340439931) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw146,pw61,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (80233/8388608:ℚ) (6301251099,6301251102) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8382103/8388608:ℚ) (9987712094305,9987712094308) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5953897/8388608:ℚ) (5807873909398,5807873909422) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2360983/8388608:ℚ) (1340677553383,1340677553404) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw146,pw141,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower (2-qHi) (2-qLo) (512/363:ℚ) (11534303784084,11534303784129) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-91/128:ℚ) (-363/512:ℚ) pw155.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-91/128:ℚ):ℝ) ((-363/512:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(363/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw156 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (9/1024:ℚ) pw156.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((9/1024:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000110010000 : Fin 3 → ℚ := ![(7935/16384:ℚ), (10468749/16777216:ℚ), (-77569/16384:ℚ)]

private def mixed_001001000000110010000 : ℚ := (-107/16:ℚ)

private def form_001001000000110010000 : CornerBilinear := cornerBilinearOf 1 shift_001001000000110010000 mixed_001001000000110010000

private theorem check_001001000000110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000110010000) (cross:=mixed_001001000000110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000110010000) (ps:=profiles) box_001001000000110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_001001000000110010001 : RayRectangle := box_00100100000011001000.half true true

private theorem check_001001000000110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110010001 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000110010001) (main:=1) ![⟨(5810482379866,5810482379890),
    (8190811634042,8190811634075),
    (8177641159418,8177641159451)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6004027920,6004027923),
    (627023032429,627023032463),
    (666883404649,666883404685)⟩,⟨(1335476487988,1335476488009),
    (4771120283239,4771120283307),
    (4742086011099,4742086011167)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000011001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001000 :=
  adaptiveCornerCheck_split box_00100100000011001000 true check_001001000000110010000 check_001001000000110010001

private def box_00100100000011001001 : RayRectangle := box_0010010000001100100.half false true

private def pw157 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (168689/16777216:ℚ) (6820659906,6820659909) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (16772367/16777216:ℚ) (9995419482315,9995419482318) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (11899633/16777216:ℚ) (5801566352693,5801566352718) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (4713743/16777216:ℚ) (1336979020773,1336979020794) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw146,pw157,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (181/256:ℚ) (5772525260913,5772525260937) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (323523/33554432:ℚ) (6382071932,6382071935) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33493053/33554432:ℚ) (9971022799065,9971022799068) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (23785411/33554432:ℚ) (5796214141251,5796214141275) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (9506877/33554432:ℚ) (1354868022049,1354868022071) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw162,pw61,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (178321/16777216:ℚ) (7448158645,7448158648) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16762735/16777216:ℚ) (9986323090152,9986323090155) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (11876497/16777216:ℚ) (5783698520682,5783698520706) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4736879/16777216:ℚ) (1347394722740,1347394722762) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw162,pw157,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (256/181:ℚ) (11547517337664,11547517337710) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-363/512:ℚ) (-181/256:ℚ) pw171.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-363/512:ℚ):ℝ) ((-181/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(181/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw156.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000011001001 : Fin 3 → ℚ := ![(7757/16384:ℚ), (10340221/16777216:ℚ), (-145875/32768:ℚ)]

private def mixed_00100100000011001001 : ℚ := (-201/32:ℚ)

private def form_00100100000011001001 : CornerBilinear := cornerBilinearOf 1 shift_00100100000011001001 mixed_00100100000011001001

private theorem check_00100100000011001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000011001001) (cross:=mixed_00100100000011001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000011001001) (ps:=profiles) box_00100100000011001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0010010000001100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100100 :=
  adaptiveCornerCheck_split box_0010010000001100100 false check_00100100000011001000 check_00100100000011001001

private def box_0010010000001100101 : RayRectangle := box_001001000000110010.half true true

private def box_00100100000011001010 : RayRectangle := box_0010010000001100101.half false false

private theorem check_00100100000011001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001010 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000011001010) (main:=1) ![⟨(5810482379866,5810482379890),
    (8190811634042,8190811634075),
    (8177641159418,8177641159451)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7574532044,7574532048),
    (666883404649,666883404685),
    (741938606226,741938606264)⟩,⟨(1324449803880,1324449803901),
    (4761456152524,4761456152591),
    (4722659568330,4722659568398)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000011001011 : RayRectangle := box_0010010000001100101.half false true

private def box_001001000000110010110 : RayRectangle := box_00100100000011001011.half true false

private def box_0010010000001100101100 : RayRectangle := box_001001000000110010110.half false false

private theorem check_0010010000001100101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100101100 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000001100101100) (main:=1) ![⟨(5791492343735,5791492343760),
    (8177641159418,8177641159451),
    (8171050275599,8171050275632)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7036135556,7036135560),
    (666883404649,666883404685),
    (705120074066,705120074103)⟩,⟨(1339159542896,1339159542917),
    (4771120283239,4771120283307),
    (4751778084733,4751778084800)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000001100101101 : RayRectangle := box_001001000000110010110.half false true

private def pw172 := cornerPower qLo qHi (725/1024:ℚ) (5785167431454,5785167431478) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (346981/33554432:ℚ) (7130917303,7130917306) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (33535131/33554432:ℚ) (9990884597854,9990884597857) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (23776101/33554432:ℚ) (5792618695752,5792618695776) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (9450651/33554432:ℚ) (1342189670652,1342189670673) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw172,pw157,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (181845/16777216:ℚ) (7682796218,7682796221) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16775595/16777216:ℚ) (9998468666309,9998468666312) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (11880021/16777216:ℚ) (5786418777215,5786418777239) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (4716971/16777216:ℚ) (1338430457736,1338430457757) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw172,pw177,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (373445/33554432:ℚ) (8011962654,8011962658) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33541435/33554432:ℚ) (9993861489368,9993861489371) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (23737029/33554432:ℚ) (5777538391630,5777538391654) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (9456955/33554432:ℚ) (1343608963703,1343608963724) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw162,pw177,![pw182,pw183,pw184,pw185]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-725/1024:ℚ) (-181/256:ℚ) pw171.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-725/1024:ℚ):ℝ) ((-181/256:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(181/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw186 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw186.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001100101101 : Fin 3 → ℚ := ![(7663/16384:ℚ), (1284325/2097152:ℚ), (-68475/16384:ℚ)]

private def mixed_0010010000001100101101 : ℚ := (-47/8:ℚ)

private def form_0010010000001100101101 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001100101101 mixed_0010010000001100101101

private theorem check_0010010000001100101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001100101101) (cross:=mixed_0010010000001100101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001100101101) (ps:=profiles) box_0010010000001100101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_001001000000110010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110010110 :=
  adaptiveCornerCheck_split box_001001000000110010110 false check_0010010000001100101100 check_0010010000001100101101

private def box_001001000000110010111 : RayRectangle := box_00100100000011001011.half true true

private theorem check_001001000000110010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110010111 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000110010111) (main:=1) ![⟨(5785167431454,5785167431478),
    (8177641159418,8177641159451),
    (8164455617645,8164455617678)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8127439668,8127439671),
    (705120074066,705120074103),
    (741938606226,741938606264)⟩,⟨(1335476487988,1335476488009),
    (4771120283239,4771120283307),
    (4742086011099,4742086011167)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000011001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001011 :=
  adaptiveCornerCheck_split box_00100100000011001011 true check_001001000000110010110 check_001001000000110010111

private theorem check_0010010000001100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100101 :=
  adaptiveCornerCheck_split box_0010010000001100101 false check_00100100000011001010 check_00100100000011001011

private theorem check_001001000000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110010 :=
  adaptiveCornerCheck_split box_001001000000110010 true check_0010010000001100100 check_0010010000001100101

private def box_001001000000110011 : RayRectangle := box_00100100000011001.half false true

private def box_0010010000001100110 : RayRectangle := box_001001000000110011.half true false

private def pw187 := cornerPower qLo qHi (395833/33554432:ℚ) (8786486495,8786486499) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33486279/33554432:ℚ) (9967826676212,9967826676215) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (23661113/33554432:ℚ) (5748279210202,5748279210226) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (9565639/33554432:ℚ) (1368165167808,1368165167830) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw52,pw157,![pw187,pw188,pw189,pw190]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-181/256:ℚ) (-45/64:ℚ) pw62.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-181/256:ℚ):ℝ) ((-45/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(45/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001100110 : Fin 3 → ℚ := ![(30115/65536:ℚ), (1271871/2097152:ℚ), (-136825/32768:ℚ)]

private def mixed_0010010000001100110 : ℚ := (-377/64:ℚ)

private def form_0010010000001100110 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001100110 mixed_0010010000001100110

private theorem check_0010010000001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001100110) (cross:=mixed_0010010000001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001100110) (ps:=profiles) box_0010010000001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt24 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap25Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0010010000001100111 : RayRectangle := box_001001000000110011.half true true

private def box_00100100000011001110 : RayRectangle := box_0010010000001100111.half false false

private def box_001001000000110011100 : RayRectangle := box_00100100000011001110.half true false

private def pw191 := cornerPower qLo qHi (361/512:ℚ) (5747271556395,5747271556420) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (188065/16777216:ℚ) (8103455463,8103455466) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16752991/16777216:ℚ) (9977124036519,9977124036522) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (11853473/16777216:ℚ) (5765937387674,5765937387699) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4759903/16777216:ℚ) (1357789588201,1357789588222) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw191,pw157,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (393115/33554432:ℚ) (8691053671,8691053675) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (33521765/33554432:ℚ) (9984573952842,9984573952846) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (23691163/33554432:ℚ) (5759854381216,5759854381241) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (9502821/33554432:ℚ) (1353951966403,1353951966424) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw191,pw177,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower (2-qHi) (2-qLo) (512/361:ℚ) (11560782643472,11560782643518) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-181/256:ℚ) (-361/512:ℚ) pw200.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-181/256:ℚ):ℝ) ((-361/512:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw200 (B:=(361/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000110011100 : Fin 3 → ℚ := ![(3775/8192:ℚ), (2548197/4194304:ℚ), (-66303/16384:ℚ)]

private def mixed_001001000000110011100 : ℚ := (-91/16:ℚ)

private def form_001001000000110011100 : CornerBilinear := cornerBilinearOf 1 shift_001001000000110011100 mixed_001001000000110011100

private theorem check_001001000000110011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000110011100) (cross:=mixed_001001000000110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000110011100) (ps:=profiles) box_001001000000110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_001001000000110011101 : RayRectangle := box_00100100000011001110.half true true

private def box_0010010000001100111010 : RayRectangle := box_001001000000110011101.half false false

private theorem check_0010010000001100111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100111010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000001100111010) (main:=1) ![⟨(5766208004114,5766208004139),
    (8164455617645,8164455617678),
    (8157857178177,8157857178210)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8127439668,8127439671),
    (705120074066,705120074103),
    (741938606226,741938606264)⟩,⟨(1346536876812,1346536876833),
    (4780770545071,4780770545138),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000001100111011 : RayRectangle := box_001001000000110011101.half false true

private def pw201 := cornerPower qLo qHi (723/1024:ℚ) (5759893300607,5759893300631) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (383253/33554432:ℚ) (8348027532,8348027536) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (33531627/33554432:ℚ) (9989230071262,9989230071265) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (23714069/33554432:ℚ) (5768683475417,5768683475441) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (9479915/33554432:ℚ) (1348782894603,1348782894625) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw201,pw177,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (400299/33554432:ℚ) (8944127618,8944127622) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (33547349/33554432:ℚ) (9996654511610,9996654511613) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (23698347/33554432:ℚ) (5762622909424,5762622909449) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (9462869/33554432:ℚ) (1344940954741,1344940954762) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw201,pw206,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (51281/4194304:ℚ) (9299011947,9299011950) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (4192175/4194304:ℚ) (9991956033317,9991956033320) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (2959441/4194304:ℚ) (5753830753048,5753830753072) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1185711/4194304:ℚ) (1350084968089,1350084968110) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw191,pw206,![pw211,pw212,pw213,pw214]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-723/1024:ℚ) (-361/512:ℚ) pw200.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-723/1024:ℚ):ℝ) ((-361/512:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw200 (B:=(361/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (1024/11:ℚ) (65640268713180,65640268716355) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (3/256:ℚ) pw215.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw215 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001100111011 : Fin 3 → ℚ := ![(7479/16384:ℚ), (5071577/8388608:ℚ), (-63563/16384:ℚ)]

private def mixed_0010010000001100111011 : ℚ := (-87/16:ℚ)

private def form_0010010000001100111011 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001100111011 mixed_0010010000001100111011

private theorem check_0010010000001100111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001100111011) (cross:=mixed_0010010000001100111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001100111011) (ps:=profiles) box_0010010000001100111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_001001000000110011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110011101 :=
  adaptiveCornerCheck_split box_001001000000110011101 false check_0010010000001100111010 check_0010010000001100111011

private theorem check_00100100000011001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001110 :=
  adaptiveCornerCheck_split box_00100100000011001110 true check_001001000000110011100 check_001001000000110011101

private def box_00100100000011001111 : RayRectangle := box_0010010000001100111.half false true

private def pw216 := cornerPower qLo qHi (430295/33554432:ℚ) (10029446238,10029446241) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33517353/33554432:ℚ) (9982491187045,9982491187048) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (23630039/33554432:ℚ) (5736318637996,5736318638020) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (9531177/33554432:ℚ) (1360361012236,1360361012257) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw52,pw206,![pw216,pw217,pw218,pw219]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-361/512:ℚ) (-45/64:ℚ) pw62.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-361/512:ℚ):ℝ) ((-45/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(45/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw186.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000011001111 : Fin 3 → ℚ := ![(14785/32768:ℚ), (10079813/16777216:ℚ), (-62767/16384:ℚ)]

private def mixed_00100100000011001111 : ℚ := (-43/8:ℚ)

private def form_00100100000011001111 : CornerBilinear := cornerBilinearOf 1 shift_00100100000011001111 mixed_00100100000011001111

private theorem check_00100100000011001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000011001111) (cross:=mixed_00100100000011001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000011001111) (ps:=profiles) box_00100100000011001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt41 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0010010000001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100111 :=
  adaptiveCornerCheck_split box_0010010000001100111 false check_00100100000011001110 check_00100100000011001111

private theorem check_001001000000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110011 :=
  adaptiveCornerCheck_split box_001001000000110011 true check_0010010000001100110 check_0010010000001100111

private theorem check_00100100000011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011001 :=
  adaptiveCornerCheck_split box_00100100000011001 false check_001001000000110010 check_001001000000110011

private theorem check_0010010000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001100 :=
  adaptiveCornerCheck_split box_0010010000001100 false check_00100100000011000 check_00100100000011001

private def box_0010010000001101 : RayRectangle := box_001001000000110.half true true

private def box_00100100000011010 : RayRectangle := box_0010010000001101.half false false

private theorem check_00100100000011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011010 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000011010) (main:=1) ![⟨(5873948022097,5873948022121),
    (8243344026051,8243344026083),
    (8190811634042,8190811634075)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(1266213106060,1266213106081),
    (4722659568330,4722659568398),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000011011 : RayRectangle := box_0010010000001101.half false true

private def box_001001000000110110 : RayRectangle := box_00100100000011011.half false false

private theorem check_001001000000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110110 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000110110) (main:=1) ![⟨(5797819806384,5797819806408),
    (8190811634042,8190811634075),
    (8164455617645,8164455617678)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(1309800114653,1309800114674),
    (4761456152524,4761456152591),
    (4683635521618,4683635521686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000000110111 : RayRectangle := box_00100100000011011.half false true

private def box_0010010000001101110 : RayRectangle := box_001001000000110111.half true false

private def box_00100100000011011100 : RayRectangle := box_0010010000001101110.half false false

private theorem check_00100100000011011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011011100 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000011011100) (main:=1) ![⟨(5759893300607,5759893300631),
    (8164455617645,8164455617678),
    (8151254949791,8151254949825)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9870653213,9870653217),
    (741938606226,741938606264),
    (811950084490,811950084530)⟩,⟨(1339159542896,1339159542917),
    (4780770545071,4780770545138),
    (4742086011099,4742086011167)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000011011101 : RayRectangle := box_0010010000001101110.half false true

private def box_001001000000110111010 : RayRectangle := box_00100100000011011101.half true false

private def pw220 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (427523/33554432:ℚ) (9927233958,9927233961) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (33552893/33554432:ℚ) (9999273054430,9999273054433) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (23660035/33554432:ℚ) (5747864127485,5747864127510) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (9468413/33554432:ℚ) (1346190054170,1346190054191) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw191,pw220,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (223867/16777216:ℚ) (10681285949,10681285953) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (16766341/16777216:ℚ) (9989728212891,9989728212894) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (11807355/16777216:ℚ) (5730421799565,5730421799590) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (4756869/16777216:ℚ) (1356418112999,1356418113020) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw52,pw220,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw229.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000110111010 : Fin 3 → ℚ := ![(14689/32768:ℚ), (10047749/16777216:ℚ), (-60095/16384:ℚ)]

private def mixed_001001000000110111010 : ℚ := (-41/8:ℚ)

private def form_001001000000110111010 : CornerBilinear := cornerBilinearOf 1 shift_001001000000110111010 mixed_001001000000110111010

private theorem check_001001000000110111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000110111010) (cross:=mixed_001001000000110111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000110111010) (ps:=profiles) box_001001000000110111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_001001000000110111011 : RayRectangle := box_00100100000011011101.half true true

private theorem check_001001000000110111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110111011 :=
  adaptiveCornerCheck_omitted (r:=box_001001000000110111011) (main:=1) ![⟨(5734660034149,5734660034173),
    (8151254949791,8151254949825),
    (8138039096533,8138039096566)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(10479102518,10479102521),
    (777503760933,777503760972),
    (811950084490,811950084530)⟩,⟨(1350231150439,1350231150460),
    (4790407005642,4790407005709),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000011011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011011101 :=
  adaptiveCornerCheck_split box_00100100000011011101 true check_001001000000110111010 check_001001000000110111011

private theorem check_0010010000001101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001101110 :=
  adaptiveCornerCheck_split box_0010010000001101110 false check_00100100000011011100 check_00100100000011011101

private def box_0010010000001101111 : RayRectangle := box_001001000000110111.half true true

private theorem check_0010010000001101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001101111 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000001101111) (main:=1) ![⟨(5747271556395,5747271556420),
    (8164455617645,8164455617678),
    (8138039096533,8138039096566)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(1331797178044,1331797178065),
    (4780770545071,4780770545138),
    (4722659568330,4722659568398)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110111 :=
  adaptiveCornerCheck_split box_001001000000110111 true check_0010010000001101110 check_0010010000001101111

private theorem check_00100100000011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011011 :=
  adaptiveCornerCheck_split box_00100100000011011 false check_001001000000110110 check_001001000000110111

private theorem check_0010010000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001101 :=
  adaptiveCornerCheck_split box_0010010000001101 false check_00100100000011010 check_00100100000011011

private theorem check_001001000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000110 :=
  adaptiveCornerCheck_split box_001001000000110 true check_0010010000001100 check_0010010000001101

private def box_001001000000111 : RayRectangle := box_00100100000011.half false true

private def box_0010010000001110 : RayRectangle := box_001001000000111.half false false

private def box_00100100000011100 : RayRectangle := box_0010010000001110.half true false

private def pw230 := cornerPower qLo qHi (89/128:ℚ) (5621617296675,5621617296700) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (110357/8388608:ℚ) (10443831568,10443831571) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8343787/8388608:ℚ) (9915446633287,9915446633290) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (5877525/8388608:ℚ) (5690239687384,5690239687409) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (2445547/8388608:ℚ) (1417579955807,1417579955828) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw230,pw61,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (512357/33554432:ℚ) (13225960322,13225960326) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (33435291/33554432:ℚ) (9943781550102,9943781550106) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (23449957/33554432:ℚ) (5667185226085,5667185226109) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (9711259/33554432:ℚ) (1401323290724,1401323290746) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw230,pw206,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower (2-qHi) (2-qLo) (128/89:ℚ) (11627897713514,11627897713562) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-45/64:ℚ) (-89/128:ℚ) pw239.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-45/64:ℚ):ℝ) ((-89/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw239 (B:=(89/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw156.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000011100 : Fin 3 → ℚ := ![(7099/16384:ℚ), (4933363/8388608:ℚ), (-236259/65536:ℚ)]

private def mixed_00100100000011100 : ℚ := (-1297/256:ℚ)

private def form_00100100000011100 : CornerBilinear := cornerBilinearOf 1 shift_00100100000011100 mixed_00100100000011100

private theorem check_00100100000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000011100) (cross:=mixed_00100100000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000011100) (ps:=profiles) box_00100100000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt42 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_00100100000011101 : RayRectangle := box_0010010000001110.half true true

private def box_001001000000111010 : RayRectangle := box_00100100000011101.half false false

private def box_0010010000001110100 : RayRectangle := box_001001000000111010.half true false

private def pw240 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (465307/33554432:ℚ) (11353332046,11353332050) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (33547877/33554432:ℚ) (9996903885735,9996903885738) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (23599515/33554432:ℚ) (5724578718373,5724578718397) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (9496165/33554432:ℚ) (1352449191181,1352449191202) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw52,pw240,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (179/256:ℚ) (5671755958657,5671755958681) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (117741/8388608:ℚ) (11572879244,11572879247) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8369171/8388608:ℚ) (9963300190462,9963300190466) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (5884909/8388608:ℚ) (5701574289467,5701574289492) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2405395/8388608:ℚ) (1380868433220,1380868433242) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw245,pw206,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (253293/16777216:ℚ) (12990623839,12990623843) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (16753299/16777216:ℚ) (9977414763314,9977414763317) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (11754861/16777216:ℚ) (5690094681765,5690094681789) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (4792979/16777216:ℚ) (1372774261320,1372774261341) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw245,pw240,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower (2-qHi) (2-qLo) (256/179:ℚ) (11600892559739,11600892559786) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-45/64:ℚ) (-179/256:ℚ) pw254.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-45/64:ℚ):ℝ) ((-179/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw254 (B:=(179/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw229.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001110100 : Fin 3 → ℚ := ![(28527/65536:ℚ), (9895373/16777216:ℚ), (-28011/8192:ℚ)]

private def mixed_0010010000001110100 : ℚ := (-305/64:ℚ)

private def form_0010010000001110100 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001110100 mixed_0010010000001110100

private theorem check_0010010000001110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001110100) (cross:=mixed_0010010000001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001110100) (ps:=profiles) box_0010010000001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0010010000001110101 : RayRectangle := box_001001000000111010.half true true

private def box_00100100000011101010 : RayRectangle := box_0010010000001110101.half false false

private theorem check_00100100000011101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011101010 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000011101010) (main:=1) ![⟨(5709467679089,5709467679114),
    (8138039096533,8138039096566),
    (8124807998145,8124807998179)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(1353929158271,1353929158292),
    (4800029732016,4800029732083),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000011101011 : RayRectangle := box_0010010000001110101.half false true

private def box_001001000000111010110 : RayRectangle := box_00100100000011101011.half true false

private def pw255 := cornerPower qLo qHi (359/512:ℚ) (5696886858074,5696886858099) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (242929/16777216:ℚ) (12158296342,12158296346) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (16763663/16777216:ℚ) (9987199353675,9987199353678) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (11777265/16777216:ℚ) (5707293100430,5707293100454) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4770575/16777216:ℚ) (1362617771968,1362617771990) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw255,pw240,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (15/1024:ℚ) (12383630803,12383630807) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (125927/8388608:ℚ) (12873845096,12873845099) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (8385561/8388608:ℚ) (9994243541180,9994243541183) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (5884903/8388608:ℚ) (5701565075956,5701565075981) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (2380825/8388608:ℚ) (1358579525978,1358579525999) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw255,pw260,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (524579/33554432:ℚ) (13729490505,13729490509) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (33521373/33554432:ℚ) (9984388895537,9984388895540) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (23494947/33554432:ℚ) (5684427871958,5684427871982) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (9567965/33554432:ℚ) (1368692499812,1368692499834) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw245,pw260,![pw265,pw266,pw267,pw268]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-359/512:ℚ) (-179/256:ℚ) pw254.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-359/512:ℚ):ℝ) ((-179/256:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw254 (B:=(179/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw269 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (15/1024:ℚ) pw269.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw269 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000111010110 : Fin 3 → ℚ := ![(7021/16384:ℚ), (19177/32768:ℚ), (-52803/16384:ℚ)]

private def mixed_001001000000111010110 : ℚ := (-143/32:ℚ)

private def form_001001000000111010110 : CornerBilinear := cornerBilinearOf 1 shift_001001000000111010110 mixed_001001000000111010110

private theorem check_001001000000111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000111010110) (cross:=mixed_001001000000111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000111010110) (ps:=profiles) box_001001000000111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_001001000000111010111 : RayRectangle := box_00100100000011101011.half true true

private def box_0010010000001110101110 : RayRectangle := box_001001000000111010111.half false false

private theorem check_0010010000001110101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001110101110 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000001110101110) (main:=1) ![⟨(5690600289282,5690600289306),
    (8124807998145,8124807998179),
    (8118186713255,8118186713289)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13044233302,13044233306),
    (845389196257,845389196298),
    (877914951986,877914952028)⟩,⟨(1361336365860,1361336365881),
    (4800029732016,4800029732083),
    (4780770545071,4780770545138)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000001110101111 : RayRectangle := box_001001000000111010111.half false true

private def pw270 := cornerPower qLo qHi (717/1024:ℚ) (5684316282621,5684316282645) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (514123/33554432:ℚ) (13298287518,13298287522) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (33531829/33554432:ℚ) (9989325449328,9989325449331) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (23517259/33554432:ℚ) (5692986228558,5692986228583) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (9545653/33554432:ℚ) (1363637194445,1363637194467) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw270,pw260,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (532163/33554432:ℚ) (14045419682,14045419686) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (33546557/33554432:ℚ) (9996280454727,9996280454730) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (23502531/33554432:ℚ) (5687336382248,5687336382273) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (9527613/33554432:ℚ) (1359554860440,1359554860461) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw270,pw275,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (542689/33554432:ℚ) (14488284158,14488284161) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (33536031/33554432:ℚ) (9991309578199,9991309578202) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (23480289/33554432:ℚ) (5678807995890,5678807995915) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (9549855/33554432:ℚ) (1364588728079,1364588728100) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw245,pw275,![pw280,pw281,pw282,pw283]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-717/1024:ℚ) (-179/256:ℚ) pw254.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-717/1024:ℚ):ℝ) ((-179/256:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw254 (B:=(179/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (1024/15:ℚ) (57711902464583,57711902467185) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (1/64:ℚ) pw284.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001110101111 : Fin 3 → ℚ := ![(3489/8192:ℚ), (9789591/16777216:ℚ), (-25923/8192:ℚ)]

private def mixed_0010010000001110101111 : ℚ := (-35/8:ℚ)

private def form_0010010000001110101111 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001110101111 mixed_0010010000001110101111

private theorem check_0010010000001110101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001110101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001110101111) (cross:=mixed_0010010000001110101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001110101111) (ps:=profiles) box_0010010000001110101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_001001000000111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000111010111 :=
  adaptiveCornerCheck_split box_001001000000111010111 false check_0010010000001110101110 check_0010010000001110101111

private theorem check_00100100000011101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011101011 :=
  adaptiveCornerCheck_split box_00100100000011101011 true check_001001000000111010110 check_001001000000111010111

private theorem check_0010010000001110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001110101 :=
  adaptiveCornerCheck_split box_0010010000001110101 false check_00100100000011101010 check_00100100000011101011

private theorem check_001001000000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000111010 :=
  adaptiveCornerCheck_split box_001001000000111010 true check_0010010000001110100 check_0010010000001110101

private def box_001001000000111011 : RayRectangle := box_00100100000011101.half false true

private def pw285 := cornerPower qLo qHi (292595/16777216:ℚ) (16327434222,16327434225) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (16746765/16777216:ℚ) (9971247872455,9971247872458) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (11695859/16777216:ℚ) (5644893558046,5644893558071) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (4819213/16777216:ℚ) (1384702361484,1384702361506) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw230,pw275,![pw285,pw286,pw287,pw288]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-179/256:ℚ) (-89/128:ℚ) pw239.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-179/256:ℚ):ℝ) ((-89/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw239 (B:=(89/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw229.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000000111011 : Fin 3 → ℚ := ![(27467/65536:ℚ), (2426769/4194304:ℚ), (-204521/65536:ℚ)]

private def mixed_001001000000111011 : ℚ := (-277/64:ℚ)

private def form_001001000000111011 : CornerBilinear := cornerBilinearOf 1 shift_001001000000111011 mixed_001001000000111011

private theorem check_001001000000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000000111011) (cross:=mixed_001001000000111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000000111011) (ps:=profiles) box_001001000000111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt55 pt46 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_00100100000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011101 :=
  adaptiveCornerCheck_split box_00100100000011101 false check_001001000000111010 check_001001000000111011

private theorem check_0010010000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001110 :=
  adaptiveCornerCheck_split box_0010010000001110 true check_00100100000011100 check_00100100000011101

private def box_0010010000001111 : RayRectangle := box_001001000000111.half false true

private def pw289 := cornerPower qLo qHi (335993/16777216:ℚ) (20329002396,20329002400) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (16703367/16777216:ℚ) (9930323890960,9930323890964) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (11608185/16777216:ℚ) (5577973050864,5577973050889) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (4906887/16777216:ℚ) (1424841599794,1424841599816) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw131,pw275,![pw289,pw290,pw291,pw292]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-89/128:ℚ) (-11/16:ℚ) pw140.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-89/128:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw156.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000001111 : Fin 3 → ℚ := ![(26411/65536:ℚ), (2378825/4194304:ℚ), (-392987/131072:ℚ)]

private def mixed_0010010000001111 : ℚ := (-4273/1024:ℚ)

private def form_0010010000001111 : CornerBilinear := cornerBilinearOf 1 shift_0010010000001111 mixed_0010010000001111

private theorem check_0010010000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000001111) (cross:=mixed_0010010000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000001111) (ps:=profiles) box_0010010000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt56 pt26 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_001001000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000111 :=
  adaptiveCornerCheck_split box_001001000000111 false check_0010010000001110 check_0010010000001111

private theorem check_00100100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000011 :=
  adaptiveCornerCheck_split box_00100100000011 false check_001001000000110 check_001001000000111

private theorem check_0010010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000001 :=
  adaptiveCornerCheck_split box_0010010000001 true check_00100100000010 check_00100100000011

private theorem check_001001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000000 :=
  adaptiveCornerCheck_split box_001001000000 false check_0010010000000 check_0010010000001

private def box_001001000001 : RayRectangle := box_00100100000.half true true

private def box_0010010000010 : RayRectangle := box_001001000001.half false false

private theorem check_0010010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000010) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010000011 : RayRectangle := box_001001000001.half false true

private def box_00100100000110 : RayRectangle := box_0010010000011.half false false

private theorem check_00100100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000110 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000110) (main:=1) ![⟨(5823155146076,5823155146100),
    (8243344026051,8243344026083),
    (8138039096533,8138039096566)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000111 : RayRectangle := box_0010010000011.half false true

private def box_001001000001110 : RayRectangle := box_00100100000111.half true false

private def box_0010010000011100 : RayRectangle := box_001001000001110.half false false

private def box_00100100000111000 : RayRectangle := box_0010010000011100.half true false

private def box_001001000001110000 : RayRectangle := box_00100100000111000.half false false

private theorem check_001001000001110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110000 :=
  adaptiveCornerCheck_omitted (r:=box_001001000001110000) (main:=1) ![⟨(5696886858074,5696886858099),
    (8138039096533,8138039096566),
    (8111561594504,8111561594538)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(1339159542896,1339159542917),
    (4800029732016,4800029732083),
    (4722659568330,4722659568398)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000001110001 : RayRectangle := box_00100100000111000.half false true

private def box_0010010000011100010 : RayRectangle := box_001001000001110001.half true false

private def box_00100100000111000100 : RayRectangle := box_0010010000011100010.half false false

private def box_001001000001110001000 : RayRectangle := box_00100100000111000100.half true false

private def pw293 := cornerPower qLo qHi (17/1024:ℚ) (15100900715,15100900719) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (560911/33554432:ℚ) (15266868838,15266868842) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (33550577/33554432:ℚ) (9998179130218,9998179130221) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (23465743/33554432:ℚ) (5673233089011,5673233089035) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (9531633/33554432:ℚ) (1360464168963,1360464168984) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw245,pw293,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (357/512:ℚ) (5646666088970,5646666088995) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (563861/33554432:ℚ) (15394325952,15394325956) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (33514859/33554432:ℚ) (9981313919393,9981313919396) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (23435925/33554432:ℚ) (5661811346842,5661811346866) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (9594219/33554432:ℚ) (1374649794099,1374649794120) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw298,pw275,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (582215/33554432:ℚ) (16196069028,16196069032) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (33529273/33554432:ℚ) (9988118611046,9988118611049) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (23421511/33554432:ℚ) (5656293131218,5656293131243) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (9575865/33554432:ℚ) (1370484084108,1370484084129) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw298,pw293,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower (2-qHi) (2-qLo) (512/357:ℚ) (11614368376584,11614368376632) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (-179/256:ℚ) (-357/512:ℚ) pw307.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-179/256:ℚ):ℝ) ((-357/512:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(357/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw308 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (17/1024:ℚ) pw308.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000001110001000 : Fin 3 → ℚ := ![(3427/8192:ℚ), (9702599/16777216:ℚ), (-24547/8192:ℚ)]

private def mixed_001001000001110001000 : ℚ := (-33/8:ℚ)

private def form_001001000001110001000 : CornerBilinear := cornerBilinearOf 1 shift_001001000001110001000 mixed_001001000001110001000

private theorem check_001001000001110001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000001110001000) (cross:=mixed_001001000001110001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000001110001000) (ps:=profiles) box_001001000001110001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_001001000001110001001 : RayRectangle := box_00100100000111000100.half true true

private theorem check_001001000001110001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001000001110001001) (main:=1) ![⟨(5659205892123,5659205892148),
    (8111561594504,8111561594538),
    (8098299825079,8098299825113)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(15810883800,15810883804),
    (909607196120,909607196163),
    (940534548644,940534548688)⟩,⟨(1365045560290,1365045560311),
    (4809638790703,4809638790770),
    (4780770545071,4780770545138)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000111000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111000100 :=
  adaptiveCornerCheck_split box_00100100000111000100 true check_001001000001110001000 check_001001000001110001001

private def box_00100100000111000101 : RayRectangle := box_0010010000011100010.half false true

private def pw309 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (600675/33554432:ℚ) (17017495134,17017495137) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (33543581/33554432:ℚ) (9994874953827,9994874953830) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (23407203/33554432:ℚ) (5650817460660,5650817460685) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (9557405/33554432:ℚ) (1366299024336,1366299024358) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw298,pw309,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (622255/33554432:ℚ) (17996633334,17996633338) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33522001/33554432:ℚ) (9984685365504,9984685365507) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (23363247/33554432:ℚ) (5634007749498,5634007749522) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (9601361/33554432:ℚ) (1376272036759,1376272036781) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw230,pw309,![pw314,pw315,pw316,pw317]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-357/512:ℚ) (-89/128:ℚ) pw239.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-357/512:ℚ):ℝ) ((-89/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw239 (B:=(89/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw308.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000111000101 : Fin 3 → ℚ := ![(13447/32768:ℚ), (4805135/8388608:ℚ), (-93653/32768:ℚ)]

private def mixed_00100100000111000101 : ℚ := (-251/64:ℚ)

private def form_00100100000111000101 : CornerBilinear := cornerBilinearOf 1 shift_00100100000111000101 mixed_00100100000111000101

private theorem check_00100100000111000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000111000101) (cross:=mixed_00100100000111000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000111000101) (ps:=profiles) box_00100100000111000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt56 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_0010010000011100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011100010 :=
  adaptiveCornerCheck_split box_0010010000011100010 false check_00100100000111000100 check_00100100000111000101

private def box_0010010000011100011 : RayRectangle := box_001001000001110001.half true true

private theorem check_0010010000011100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011100011 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000011100011) (main:=1) ![⟨(5646666088970,5646666088995),
    (8111561594504,8111561594538),
    (8085022628927,8085022628962)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(18012083763,18012083767),
    (940534548644,940534548688),
    (1000325106974,1000325107019)⟩,⟨(1361336365860,1361336365881),
    (4819234247664,4819234247731),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000001110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110001 :=
  adaptiveCornerCheck_split box_001001000001110001 true check_0010010000011100010 check_0010010000011100011

private theorem check_00100100000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111000 :=
  adaptiveCornerCheck_split box_00100100000111000 false check_001001000001110000 check_001001000001110001

private def box_00100100000111001 : RayRectangle := box_0010010000011100.half true true

private theorem check_00100100000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000111001) (main:=1) ![⟨(5671755958657,5671755958681),
    (8138039096533,8138039096566),
    (8085022628927,8085022628962)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(1324449803880,1324449803901),
    (4800029732016,4800029732083),
    (4683635521618,4683635521686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011100 :=
  adaptiveCornerCheck_split box_0010010000011100 true check_00100100000111000 check_00100100000111001

private def box_0010010000011101 : RayRectangle := box_001001000001110.half false true

private def box_00100100000111010 : RayRectangle := box_0010010000011101.half true false

private def box_001001000001110100 : RayRectangle := box_00100100000111010.half false false

private def pw318 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (659723/33554432:ℚ) (19744156559,19744156563) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (33550069/33554432:ℚ) (9997939190745,9997939190748) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (23335179/33554432:ℚ) (5623283620123,5623283620148) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (9563893/33554432:ℚ) (1367769378018,1367769378040) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw230,pw318,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (177/256:ℚ) (5571643135853,5571643135878) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (628301/33554432:ℚ) (18274566772,18274566776) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (33450419/33554432:ℚ) (9950913436879,9950913436882) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (23303757/33554432:ℚ) (5611286954361,5611286954386) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (9726387/33554432:ℚ) (1404784764908,1404784764929) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw323,pw275,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (175943/8388608:ℚ) (21874042541,21874042545) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8376505/8388608:ℚ) (9977141970874,9977141970877) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (5812039/8388608:ℚ) (5590082121367,5590082121392) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (2412729/8388608:ℚ) (1387547453311,1387547453333) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw323,pw318,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower (2-qHi) (2-qLo) (256/177:ℚ) (11655118406310,11655118406359) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (-89/128:ℚ) (-177/256:ℚ) pw332.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-89/128:ℚ):ℝ) ((-177/256:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw332 (B:=(177/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw308.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000001110100 : Fin 3 → ℚ := ![(26177/65536:ℚ), (296383/524288:ℚ), (-175961/65536:ℚ)]

private def mixed_001001000001110100 : ℚ := (-469/128:ℚ)

private def form_001001000001110100 : CornerBilinear := cornerBilinearOf 1 shift_001001000001110100 mixed_001001000001110100

private theorem check_001001000001110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000001110100) (cross:=mixed_001001000001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000001110100) (ps:=profiles) box_001001000001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_001001000001110101 : RayRectangle := box_00100100000111010.half false true

private def pw333 := cornerPower qLo qHi (748345/33554432:ℚ) (24110144184,24110144188) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (33461447/33554432:ℚ) (9956113624444,9956113624447) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (23161657/33554432:ℚ) (5557152507241,5557152507266) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (9737415/33554432:ℚ) (1407310093914,1407310093935) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw131,pw318,![pw333,pw334,pw335,pw336]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (-177/256:ℚ) (-11/16:ℚ) pw140.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-177/256:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000001110101 : Fin 3 → ℚ := ![(25403/65536:ℚ), (4673629/8388608:ℚ), (-167111/65536:ℚ)]

private def mixed_001001000001110101 : ℚ := (-111/32:ℚ)

private def form_001001000001110101 : CornerBilinear := cornerBilinearOf 1 shift_001001000001110101 mixed_001001000001110101

private theorem check_001001000001110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000001110101) (cross:=mixed_001001000001110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000001110101) (ps:=profiles) box_001001000001110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt57 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap50Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_00100100000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111010 :=
  adaptiveCornerCheck_split box_00100100000111010 false check_001001000001110100 check_001001000001110101

private def box_00100100000111011 : RayRectangle := box_0010010000011101.half true true

private def box_001001000001110110 : RayRectangle := box_00100100000111011.half false false

private theorem check_001001000001110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110110 :=
  adaptiveCornerCheck_omitted (r:=box_001001000001110110) (main:=1) ![⟨(5596609629623,5596609629647),
    (8085022628927,8085022628962),
    (8058421710612,8058421710647)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(1368758478269,1368758478290),
    (4838384617552,4838384617619),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000001110111 : RayRectangle := box_00100100000111011.half false true

private def box_0010010000011101110 : RayRectangle := box_001001000001110111.half true false

private def pw337 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (742057/33554432:ℚ) (23789842226,23789842230) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (33533271/33554432:ℚ) (9990006326282,9990006326285) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (23220905/33554432:ℚ) (5579700094016,5579700094041) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (9612631/33554432:ℚ) (1378833354416,1378833354437) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw323,pw337,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (787045/33554432:ℚ) (26116011164,26116011168) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (33488283/33554432:ℚ) (9968772168295,9968772168298) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (23134821/33554432:ℚ) (5546950814433,5546950814458) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (9698715/33554432:ℚ) (1398455458736,1398455458757) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw131,pw337,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw346.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw346 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010000011101110 : Fin 3 → ℚ := ![(25113/65536:ℚ), (9301423/16777216:ℚ), (-19743/8192:ℚ)]

private def mixed_0010010000011101110 : ℚ := (-415/128:ℚ)

private def form_0010010000011101110 : CornerBilinear := cornerBilinearOf 1 shift_0010010000011101110 mixed_0010010000011101110

private theorem check_0010010000011101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010000011101110) (cross:=mixed_0010010000011101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010000011101110) (ps:=profiles) box_0010010000011101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_0010010000011101111 : RayRectangle := box_001001000001110111.half true true

private def box_00100100000111011110 : RayRectangle := box_0010010000011101111.half false false

private theorem check_00100100000111011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111011110 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000111011110) (main:=1) ![⟨(5559175344014,5559175344039),
    (8058421710612,8058421710647),
    (8045097864483,8045097864518)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(24382319006,24382319010),
    (1057680111100,1057680111146),
    (1112907909340,1112907909388)⟩,⟨(1383647332824,1383647332846),
    (4838384617552,4838384617619),
    (4800029732016,4800029732083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100000111011111 : RayRectangle := box_0010010000011101111.half false true

private def pw347 := cornerPower qLo qHi (353/512:ℚ) (5546717863598,5546717863623) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (382245/16777216:ℚ) (24939763279,24939763283) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (16755419/16777216:ℚ) (9979415954642,9979415954646) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (11588901/16777216:ℚ) (5563293353933,5563293353958) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (4827867/16777216:ℚ) (1388645519453,1388645519475) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw347,pw337,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (803321/33554432:ℚ) (26977174331,26977174335) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (33537543/33554432:ℚ) (9992023560199,9992023560202) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (23151097/33554432:ℚ) (5553137302655,5553137302680) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (9616903/33554432:ℚ) (1379804705409,1379804705430) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw347,pw352,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (103259/4194304:ℚ) (28198117930,28198117934) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (4189349/4194304:ℚ) (9981282293423,9981282293426) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (2888539/4194304:ℚ) (5536880224518,5536880224543) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1207461/4194304:ℚ) (1389546911600,1389546911622) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw131,pw352,![pw357,pw358,pw359,pw360]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-353/512:ℚ) (-11/16:ℚ) pw140.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-353/512:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw361 := cornerPower (2-qHi) (2-qLo) (512/11:ℚ) (49230201534901,49230201536920) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (3/128:ℚ) pw361.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw361 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000111011111 : Fin 3 → ℚ := ![(12369/32768:ℚ), (2309755/4194304:ℚ), (-75251/32768:ℚ)]

private def mixed_00100100000111011111 : ℚ := (-49/16:ℚ)

private def form_00100100000111011111 : CornerBilinear := cornerBilinearOf 1 shift_00100100000111011111 mixed_00100100000111011111

private theorem check_00100100000111011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000111011111) (cross:=mixed_00100100000111011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000111011111) (ps:=profiles) box_00100100000111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt70 pt68 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw21,pw63] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_0010010000011101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011101111 :=
  adaptiveCornerCheck_split box_0010010000011101111 false check_00100100000111011110 check_00100100000111011111

private theorem check_001001000001110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110111 :=
  adaptiveCornerCheck_split box_001001000001110111 true check_0010010000011101110 check_0010010000011101111

private theorem check_00100100000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111011 :=
  adaptiveCornerCheck_split box_00100100000111011 false check_001001000001110110 check_001001000001110111

private theorem check_0010010000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011101 :=
  adaptiveCornerCheck_split box_0010010000011101 true check_00100100000111010 check_00100100000111011

private theorem check_001001000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001110 :=
  adaptiveCornerCheck_split box_001001000001110 false check_0010010000011100 check_0010010000011101

private def box_001001000001111 : RayRectangle := box_00100100000111.half true true

private theorem check_001001000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001111 :=
  adaptiveCornerCheck_omitted (r:=box_001001000001111) (main:=1) ![⟨(5621617296675,5621617296700),
    (8138039096533,8138039096566),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(1309800114653,1309800114674),
    (4838384617552,4838384617619),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000111 :=
  adaptiveCornerCheck_split box_00100100000111 true check_001001000001110 check_001001000001111

private theorem check_0010010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000011 :=
  adaptiveCornerCheck_split box_0010010000011 false check_00100100000110 check_00100100000111

private theorem check_001001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000001 :=
  adaptiveCornerCheck_split box_001001000001 false check_0010010000010 check_0010010000011

private theorem check_00100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_split box_00100100000 true check_001001000000 check_001001000001

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-3/4:ℚ):ℝ)≤x ∧ x≤((-11/16:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_0010010000.horizontal.Contains x := hx
  have hY : box_0010010000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0010010000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private def box_0010010001 : RayRectangle := ⟨⟨(-11/16:ℚ),(-5/8:ℚ)⟩,⟨(0:ℚ),(1/16:ℚ)⟩⟩

private def box_00100100010 : RayRectangle := box_0010010001.half true false

private def box_001001000100 : RayRectangle := box_00100100010.half true false

private def pw0 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (191721/16777216:ℚ) (8354553452,8354553456) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (16585495/16777216:ℚ) (9819485335865,9819485335869) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11726057/16777216:ℚ) (5668011466010,5668011466035) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5051159/16777216:ℚ) (1491809305629,1491809305651) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (335993/16777216:ℚ) (20329002396,20329002400) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16703367/16777216:ℚ) (9930323890960,9930323890964) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (11608185/16777216:ℚ) (5577973050864,5577973050889) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4906887/16777216:ℚ) (1424841599794,1424841599816) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (546887/16777216:ℚ) (43998960440,43998960445) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16230329/16777216:ℚ) (9488297913021,9488297913027) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (11032647/16777216:ℚ) (5146039931411,5146039931437) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (5744569/16777216:ℚ) (1829192778358,1829192778382) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (1430873/33554432:ℚ) (67354331045,67354331050) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (32647847/33554432:ℚ) (9575166269684,9575166269690) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (21878105/33554432:ℚ) (5077018724375,5077018724401) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (11152039/33554432:ℚ) (1744861235768,1744861235791) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw22.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_001001000100 : Fin 3 → ℚ := ![(84561/262144:ℚ), (4290061/8388608:ℚ), (-560505/262144:ℚ)]

private def mixed_001001000100 : ℚ := (-48555/16384:ℚ)

private def form_001001000100 : CornerBilinear := cornerBilinearOf 1 shift_001001000100 mixed_001001000100

private theorem check_001001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000100) (cross:=mixed_001001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000100) (ps:=profiles) box_001001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001001000101 : RayRectangle := box_00100100010.half true true

private def box_0010010001010 : RayRectangle := box_001001000101.half false false

private def box_00100100010100 : RayRectangle := box_0010010001010.half false false

private def box_001001000101000 : RayRectangle := box_00100100010100.half true false

private def pw27 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (103259/4194304:ℚ) (28198117930,28198117934) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (4189349/4194304:ℚ) (9981282293423,9981282293426) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (2888539/4194304:ℚ) (5536880224518,5536880224543) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (1207461/4194304:ℚ) (1389546911600,1389546911622) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw27,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (43/64:ℚ) (5324253436601,5324253436627) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (212979/8388608:ℚ) (29609095080,29609095084) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (8306701/8388608:ℚ) (9845685623585,9845685623589) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (5718003/8388608:ℚ) (5447410331721,5447410331747) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2539533/8388608:ℚ) (1504893744454,1504893744477) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw32,pw6,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (506007/16777216:ℚ) (38901296598,38901296603) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (16664425/16777216:ℚ) (9893654786971,9893654786975) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (11384983/16777216:ℚ) (5408939351733,5408939351759) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4999017/16777216:ℚ) (1467475286206,1467475286228) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw32,pw27,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-43/64:ℚ) pw41.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-43/64:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(43/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_001001000101000 : Fin 3 → ℚ := ![(47119/131072:ℚ), (4512769/8388608:ℚ), (-143771/65536:ℚ)]

private def mixed_001001000101000 : ℚ := (-1503/512:ℚ)

private def form_001001000101000 : CornerBilinear := cornerBilinearOf 1 shift_001001000101000 mixed_001001000101000

private theorem check_001001000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000101000) (cross:=mixed_001001000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000101000) (ps:=profiles) box_001001000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw24,pw25,pw45] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001001000101001 : RayRectangle := box_00100100010100.half true true

private def box_0010010001010010 : RayRectangle := box_001001000101001.half false false

private def box_00100100010100100 : RayRectangle := box_0010010001010010.half true false

private def box_001001000101001000 : RayRectangle := box_00100100010100100.half false false

private def box_0010010001010010000 : RayRectangle := box_001001000101001000.half true false

private def pw46 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (432705/16777216:ℚ) (30355872261,30355872265) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (16770495/16777216:ℚ) (9993651339557,9993651339560) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (11541057/16777216:ℚ) (5526934418546,5526934418571) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4810175/16777216:ℚ) (1380588655086,1380588655107) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw46,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (175/256:ℚ) (5472189861162,5472189861187) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (217979/8388608:ℚ) (30718371215,30718371219) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (8367237/8388608:ℚ) (9959651249135,9959651249139) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (5755771/8388608:ℚ) (5504548474171,5504548474196) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2436229/8388608:ℚ) (1409028722803,1409028722825) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw51,pw27,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (911617/33554432:ℚ) (32964600867,32964600871) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33494783/33554432:ℚ) (9971839111906,9971839111909) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (22997249/33554432:ℚ) (5494761620894,5494761620919) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (9705215/33554432:ℚ) (1399941229822,1399941229844) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw51,pw46,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (256/175:ℚ) (11710218277262,11710218277313) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-175/256:ℚ) pw61.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-175/256:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(175/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw63.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001010010000 : Fin 3 → ℚ := ![(1503/4096:ℚ), (285041/524288:ℚ), (-35229/16384:ℚ)]

private def mixed_0010010001010010000 : ℚ := (-363/128:ℚ)

private def form_0010010001010010000 : CornerBilinear := cornerBilinearOf 1 shift_0010010001010010000 mixed_0010010001010010000

private theorem check_0010010001010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001010010000) (cross:=mixed_0010010001010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001010010000) (ps:=profiles) box_0010010001010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw24,pw25,pw45] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0010010001010010001 : RayRectangle := box_001001000101001000.half true true

private theorem check_0010010001010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001010010001) (main:=1) ![⟨(5496991177534,5496991177560),
    (8031758343689,8031758343724),
    (8005032025472,8005032025507)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(31437307556,31437307560),
    (1166255641400,1166255641449),
    (1217925126736,1217925126785)⟩,⟨(1391114032864,1391114032886),
    (4857481358653,4857481358720),
    (4800029732016,4800029732083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000101001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000101001000 :=
  adaptiveCornerCheck_split box_001001000101001000 true check_0010010001010010000 check_0010010001010010001

private def box_001001000101001001 : RayRectangle := box_00100100010100100.half false true

private def pw64 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (951605/33554432:ℚ) (35285667539,35285667543) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (33520331/33554432:ℚ) (9983896989161,9983896989164) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (22971701/33554432:ℚ) (5485089811898,5485089811923) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (9665227/33554432:ℚ) (1390809998688,1390809998710) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw51,pw64,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (87/128:ℚ) (5422711526804,5422711526829) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (918199/33554432:ℚ) (33342631959,33342631963) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33422665/33554432:ℚ) (9937830641613,9937830641617) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (22938295/33554432:ℚ) (5472452658418,5472452658443) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (9829705/33554432:ℚ) (1428509340863,1428509340884) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw69,pw27,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (998569/33554432:ℚ) (38085346895,38085346899) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33473367/33554432:ℚ) (9961735556836,9961735556840) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (22887593/33554432:ℚ) (5453293165177,5453293165202) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (9749335/33554432:ℚ) (1410041566274,1410041566296) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw69,pw64,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (128/87:ℚ) (11738103534835,11738103534886) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-175/256:ℚ) (-87/128:ℚ) pw78.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-175/256:ℚ):ℝ) ((-87/128:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(87/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw63.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_001001000101001001 : Fin 3 → ℚ := ![(23339/65536:ℚ), (8998959/16777216:ℚ), (-8333/4096:ℚ)]

private def mixed_001001000101001001 : ℚ := (-681/256:ℚ)

private def form_001001000101001001 : CornerBilinear := cornerBilinearOf 1 shift_001001000101001001 mixed_001001000101001001

private theorem check_001001000101001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000101001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000101001001) (cross:=mixed_001001000101001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000101001001) (ps:=profiles) box_001001000101001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw24,pw79,pw45] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00100100010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010100100 :=
  adaptiveCornerCheck_split box_00100100010100100 false check_001001000101001000 check_001001000101001001

private def box_00100100010100101 : RayRectangle := box_0010010001010010.half true true

private theorem check_00100100010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100100010100101) (main:=1) ![⟨(5472189861162,5472189861187),
    (8031758343689,8031758343724),
    (7978242246333,7978242246368)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(1383647332824,1383647332846),
    (4876524979574,4876524979641),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001010010 :=
  adaptiveCornerCheck_split box_0010010001010010 true check_00100100010100100 check_00100100010100101

private def box_0010010001010011 : RayRectangle := box_001001000101001.half false true

private def pw80 := cornerPower qLo qHi (539995/16777216:ℚ) (43123366937,43123366941) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (16761509/16777216:ℚ) (9985165483791,9985165483794) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (11418971/16777216:ℚ) (5434554873770,5434554873795) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (4833957/16777216:ℚ) (1391422881884,1391422881906) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw69,pw20,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (1176275/33554432:ℚ) (49373912858,49373912863) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33426733/33554432:ℚ) (9939747834951,9939747834954) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (22672083/33554432:ℚ) (5372132448441,5372132448466) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (9833773/33554432:ℚ) (1429446460628,1429446460649) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw32,pw20,![pw84,pw85,pw86,pw87]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-87/128:ℚ) (-43/64:ℚ) pw41.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-87/128:ℚ):ℝ) ((-43/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(43/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw63.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001010011 : Fin 3 → ℚ := ![(44667/131072:ℚ), (8827155/16777216:ℚ), (-245609/131072:ℚ)]

private def mixed_0010010001010011 : ℚ := (-1235/512:ℚ)

private def form_0010010001010011 : CornerBilinear := cornerBilinearOf 1 shift_0010010001010011 mixed_0010010001010011

private theorem check_0010010001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001010011) (cross:=mixed_0010010001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001010011) (ps:=profiles) box_0010010001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt6 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw79,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001001000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000101001 :=
  adaptiveCornerCheck_split box_001001000101001 false check_0010010001010010 check_0010010001010011

private theorem check_00100100010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010100 :=
  adaptiveCornerCheck_split box_00100100010100 true check_001001000101000 check_001001000101001

private def box_00100100010101 : RayRectangle := box_0010010001010.half false true

private def pw88 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (259765/8388608:ℚ) (40561910753,40561910757) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (8259915/8388608:ℚ) (9757937929890,9757937929894) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5633717/8388608:ℚ) (5320691877556,5320691877582) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (2623819/8388608:ℚ) (1584822484782,1584822484804) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw88,pw6,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (1372867/33554432:ℚ) (63078243861,63078243866) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33230141/33554432:ℚ) (9847252899104,9847252899108) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (22344387/33554432:ℚ) (5249585678724,5249585678750) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (10161469/33554432:ℚ) (1505677370581,1505677370603) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw88,pw20,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-43/64:ℚ) (-21/32:ℚ) pw97.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-43/64:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100010101 : Fin 3 → ℚ := ![(2639/8192:ℚ), (8608731/16777216:ℚ), (-468479/262144:ℚ)]

private def mixed_00100100010101 : ℚ := (-1181/512:ℚ)

private def form_00100100010101 : CornerBilinear := cornerBilinearOf 1 shift_00100100010101 mixed_00100100010101

private theorem check_00100100010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100010101) (cross:=mixed_00100100010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100010101) (ps:=profiles) box_00100100010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw79,pw26] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0010010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001010 :=
  adaptiveCornerCheck_split box_0010010001010 false check_00100100010100 check_00100100010101

private def box_0010010001011 : RayRectangle := box_001001000101.half false true

private def pw98 := cornerPower qLo qHi (444999/8388608:ℚ) (95202510863,95202510869) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8205753/8388608:ℚ) (9656719013776,9656719013781) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (5425735/8388608:ℚ) (5012743135373,5012743135400) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2700729/8388608:ℚ) (1659080133656,1659080133679) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw11,pw20,![pw98,pw99,pw100,pw101]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw21.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001011 : Fin 3 → ℚ := ![(147791/524288:ℚ), (4082763/8388608:ℚ), (-393299/262144:ℚ)]

private def mixed_0010010001011 : ℚ := (-3829/2048:ℚ)

private def form_0010010001011 : CornerBilinear := cornerBilinearOf 1 shift_0010010001011 mixed_0010010001011

private theorem check_0010010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001011) (cross:=mixed_0010010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001011) (ps:=profiles) box_0010010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw79,pw26] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_001001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000101 :=
  adaptiveCornerCheck_split box_001001000101 false check_0010010001010 check_0010010001011

private theorem check_00100100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100010 :=
  adaptiveCornerCheck_split box_00100100010 true check_001001000100 check_001001000101

private def box_00100100011 : RayRectangle := box_0010010001.half true true

private def box_001001000110 : RayRectangle := box_00100100011.half false false

private def box_0010010001100 : RayRectangle := box_001001000110.half true false

private def box_00100100011000 : RayRectangle := box_0010010001100.half false false

private def box_001001000110000 : RayRectangle := box_00100100011000.half true false

private theorem check_001001000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000110000 :=
  adaptiveCornerCheck_omitted (r:=box_001001000110000) (main:=1) ![⟨(5422711526804,5422711526829),
    (8031758343689,8031758343724),
    (7924470231221,7924470231258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(1368758478269,1368758478290),
    (4914454854596,4914454854663),
    (4683635521618,4683635521686)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000110001 : RayRectangle := box_00100100011000.half true true

private theorem check_001001000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000110001 :=
  adaptiveCornerCheck_omitted (r:=box_001001000110001) (main:=1) ![⟨(5422711526804,5422711526829),
    (8031758343689,8031758343724),
    (7924470231221,7924470231258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(1309800114653,1309800114674),
    (4838384617552,4838384617619),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011000 :=
  adaptiveCornerCheck_split box_00100100011000 true check_001001000110000 check_001001000110001

private def box_00100100011001 : RayRectangle := box_0010010001100.half false true

private def box_001001000110010 : RayRectangle := box_00100100011001.half true false

private def pw102 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (84009/2097152:ℚ) (60999378361,60999378366) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2095063/2097152:ℚ) (9984216585664,9984216585667) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1411113/2097152:ℚ) (5336770025954,5336770025979) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (604119/2097152:ℚ) (1390964407579,1390964407600) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw32,pw102,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1544645/33554432:ℚ) (76037883150,76037883156) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (33320507/33554432:ℚ) (9889729730947,9889729730951) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (22254021/33554432:ℚ) (5215975847571,5215975847597) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9989691/33554432:ℚ) (1465534885605,1465534885627) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw88,pw102,![pw107,pw108,pw109,pw110]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw44.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000110010 : Fin 3 → ℚ := ![(20297/65536:ℚ), (8491309/16777216:ℚ), (-51221/32768:ℚ)]

private def mixed_001001000110010 : ℚ := (-3909/2048:ℚ)

private def form_001001000110010 : CornerBilinear := cornerBilinearOf 1 shift_001001000110010 mixed_001001000110010

private theorem check_001001000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000110010) (cross:=mixed_001001000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000110010) (ps:=profiles) box_001001000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw79,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001001000110011 : RayRectangle := box_00100100011001.half true true

private def box_0010010001100110 : RayRectangle := box_001001000110011.half false false

private theorem check_0010010001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001100110 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001100110) (main:=1) ![⟨(5275274479464,5275274479489),
    (7924470231221,7924470231258),
    (7870438077136,7870438077173)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(1398595553510,1398595553531),
    (4914454854596,4914454854663),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001100111 : RayRectangle := box_001001000110011.half false true

private def pw111 := cornerPower qLo qHi (85/128:ℚ) (5226462785597,5226462785623) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (721909/16777216:ℚ) (68322679590,68322679596) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16710667/16777216:ℚ) (9937203388965,9937203388968) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (11207669/16777216:ℚ) (5276030283034,5276030283060) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (4914187/16777216:ℚ) (1428202775950,1428202775972) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw111,pw102,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (808333/16777216:ℚ) (81733292906,81733292911) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (16755315/16777216:ℚ) (9979317779537,9979317779541) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (11163021/16777216:ℚ) (5242756177621,5242756177647) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4827763/16777216:ℚ) (1388598107735,1388598107756) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw111,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (214899/4194304:ℚ) (90099826900,90099826906) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4176013/4194304:ℚ) (9930969358137,9930969358141) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2770803/4194304:ℚ) (5183472001734,5183472001760) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1226893/4194304:ℚ) (1425156873553,1425156873575) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw88,pw116,![pw121,pw122,pw123,pw124]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-85/128:ℚ) (-21/32:ℚ) pw97.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-85/128:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw125.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001100111 : Fin 3 → ℚ := ![(9685/32768:ℚ), (4174709/8388608:ℚ), (-186191/131072:ℚ)]

private def mixed_0010010001100111 : ℚ := (-1699/1024:ℚ)

private def form_0010010001100111 : CornerBilinear := cornerBilinearOf 1 shift_0010010001100111 mixed_0010010001100111

private theorem check_0010010001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001100111) (cross:=mixed_0010010001100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001100111) (ps:=profiles) box_0010010001100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw79,pw45] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_001001000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000110011 :=
  adaptiveCornerCheck_split box_001001000110011 false check_0010010001100110 check_0010010001100111

private theorem check_00100100011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011001 :=
  adaptiveCornerCheck_split box_00100100011001 true check_001001000110010 check_001001000110011

private theorem check_0010010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001100 :=
  adaptiveCornerCheck_split box_0010010001100 false check_00100100011000 check_00100100011001

private def box_0010010001101 : RayRectangle := box_001001000110.half true true

private theorem check_0010010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001101) (main:=1) ![⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1280681587941,1280681587962),
    (4914454854596,4914454854663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000110 :=
  adaptiveCornerCheck_split box_001001000110 true check_0010010001100 check_0010010001101

private def box_001001000111 : RayRectangle := box_00100100011.half false true

private def box_0010010001110 : RayRectangle := box_001001000111.half true false

private def pw126 := cornerPower qLo qHi (1069391/16777216:ℚ) (127363560132,127363560139) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (16494257/16777216:ℚ) (9734007173434,9734007173438) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (10768719/16777216:ℚ) (4952291457440,4952291457466) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (5222065/16777216:ℚ) (1572598929182,1572598929205) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw11,pw116,![pw126,pw127,pw128,pw129]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw44.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0010010001110 : Fin 3 → ℚ := ![(142081/524288:ℚ), (2017663/4194304:ℚ), (-172931/131072:ℚ)]

private def mixed_0010010001110 : ℚ := (-12461/8192:ℚ)

private def form_0010010001110 : CornerBilinear := cornerBilinearOf 1 shift_0010010001110 mixed_0010010001110

private theorem check_0010010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001110) (cross:=mixed_0010010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001110) (ps:=profiles) box_0010010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt22 pt17 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw24,pw79,pw26] (by decide +kernel) (gx:=gap12Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0010010001111 : RayRectangle := box_001001000111.half true true

private def box_00100100011110 : RayRectangle := box_0010010001111.half false false

private def box_001001000111100 : RayRectangle := box_00100100011110.half false false

private theorem check_001001000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000111100 :=
  adaptiveCornerCheck_omitted (r:=box_001001000111100) (main:=1) ![⟨(5081035377300,5081035377326),
    (7816141442623,7816141442661),
    (7761575861093,7761575861132)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1428669427609,1428669427630),
    (4989698655708,4989698655774),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001000111101 : RayRectangle := box_00100100011110.half false true

private def pw131 := cornerPower qLo qHi (83/128:ℚ) (5032896847427,5032896847453) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1822713/33554432:ℚ) (98849016109,98849016115) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33304583/33554432:ℚ) (9882239705905,9882239705909) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (22007801/33554432:ℚ) (5124804250992,5124804251018) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (9973767/33554432:ℚ) (1461833940066,1461833940088) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw131,pw116,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (545463/8388608:ℚ) (131452549082,131452549088) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8367433/8388608:ℚ) (9960021026309,9960021026313) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (5460663/8388608:ℚ) (5063985102660,5063985102686) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2403657/8388608:ℚ) (1379287393201,1379287393222) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw131,pw136,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (41/64:ℚ) (4937128221282,4937128221309) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1927179/33554432:ℚ) (107977783554,107977783561) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (33200117/33554432:ℚ) (9833154959243,9833154959247) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (21850123/33554432:ℚ) (5066730645491,5066730645517) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (10131445/33554432:ℚ) (1498632267693,1498632267715) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw141,pw116,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (2288991/33554432:ℚ) (141829321348,141829321355) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33362593/33554432:ℚ) (9909535414941,9909535414945) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (21687647/33554432:ℚ) (5007145829550,5007145829576) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (9769633/33554432:ℚ) (1414697357154,1414697357175) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw141,pw136,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-83/128:ℚ) (-41/64:ℚ) pw150.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-83/128:ℚ):ℝ) ((-41/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw150 (B:=(41/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw151 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw151.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw151 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001000111101 : Fin 3 → ℚ := ![(34625/131072:ℚ), (8026819/16777216:ℚ), (-159427/131072:ℚ)]

private def mixed_001001000111101 : ℚ := (-2673/2048:ℚ)

private def form_001001000111101 : CornerBilinear := cornerBilinearOf 1 shift_001001000111101 mixed_001001000111101

private theorem check_001001000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001000111101) (cross:=mixed_001001000111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001000111101) (ps:=profiles) box_001001000111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw24,pw97,pw45] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00100100011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011110 :=
  adaptiveCornerCheck_split box_00100100011110 false check_001001000111100 check_001001000111101

private def box_00100100011111 : RayRectangle := box_0010010001111.half false true

private def pw152 := cornerPower qLo qHi (2505581/33554432:ℚ) (163681111762,163681111769) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33146003/33554432:ℚ) (9807764254071,9807764254075) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (21379949/33554432:ℚ) (4895018369486,4895018369513) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (10077331/33554432:ℚ) (1485965295150,1485965295172) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw11,pw136,![pw152,pw153,pw154,pw155]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-41/64:ℚ) (-5/8:ℚ) pw21.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-41/64:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100011111 : Fin 3 → ℚ := ![(32751/131072:ℚ), (7873151/16777216:ℚ), (-304135/262144:ℚ)]

private def mixed_00100100011111 : ℚ := (-4987/4096:ℚ)

private def form_00100100011111 : CornerBilinear := cornerBilinearOf 1 shift_00100100011111 mixed_00100100011111

private theorem check_00100100011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100011111) (cross:=mixed_00100100011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100011111) (ps:=profiles) box_00100100011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw24,pw97,pw45] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0010010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001111 :=
  adaptiveCornerCheck_split box_0010010001111 false check_00100100011110 check_00100100011111

private theorem check_001001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000111 :=
  adaptiveCornerCheck_split box_001001000111 true check_0010010001110 check_0010010001111

private theorem check_00100100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100011 :=
  adaptiveCornerCheck_split box_00100100011 false check_001001000110 check_001001000111

private theorem check_0010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_split box_0010010001 true check_00100100010 check_00100100011

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-11/16:ℚ):ℝ)≤x ∧ x≤((-5/8:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_0010010001.horizontal.Contains x := hx
  have hY : box_0010010001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0010010001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private def box_001000 : RayRectangle := ⟨⟨(-1:ℚ),(-3/4:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half true false

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001 : RayRectangle := box_001000000.half true true

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 true check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (239/4194304:ℚ) (1875010,1875013) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (4456687/4194304:ℚ) (11009492384252,11009492384262) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3931921/4194304:ℚ) (9026797188498,9026797188507) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw2]⟩

private def pw5 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (946679/33554432:ℚ) (34996601871,34996601875) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (36802057/33554432:ℚ) (11576897434600,11576897434614) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30306807/33554432:ℚ) (8509994319426,8509994319438) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw5,![pw6,pw7,pw8,pw6]⟩

private def pw9 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1044763/33554432:ℚ) (40915334914,40915334918) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (34606821/33554432:ℚ) (10501642356032,10501642356038) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (28307739/33554432:ℚ) (7637635101936,7637635101952) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3149541/33554432:ℚ) (235205173142,235205173151) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw1,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (2414065/33554432:ℚ) (154307268783,154307268790) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (35334671/33554432:ℚ) (10853860794938,10853860794947) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (27579889/33554432:ℚ) (7328730468376,7328730468395) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1780239/33554432:ℚ) (95223111089,95223111095) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw5,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw20.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def shift_001000001 : Fin 3 → ℚ := ![(367797/524288:ℚ), (12720007/16777216:ℚ), (-3265703/1048576:ℚ)]

private def mixed_001000001 : ℚ := (-420711/131072:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 1 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw22,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_omitted (r:=box_001000010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000011 : RayRectangle := box_00100001.half true true

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_omitted (r:=box_001000011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw25 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (469701/4194304:ℚ) (311140654089,311140654099) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (4773179/4194304:ℚ) (12274171407347,12274171407367) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3615429/4194304:ℚ) (7902596575694,7902596575710) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw25,![pw26,pw27,pw28,pw26]⟩

private def pw29 := cornerPower qLo qHi (5461257/33554432:ℚ) (562762023032,562762023046) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (36481783/33554432:ℚ) (11417620610315,11417620610328) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (26432777/33554432:ℚ) (6851515308403,6851515308423) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1266953/33554432:ℚ) (55541190198,55541190203) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw9,pw25,![pw29,pw30,pw31,pw32]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw24.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw24 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_00100010 : Fin 3 → ℚ := ![(866029/2097152:ℚ), (4396241/8388608:ℚ), (-2603881/2097152:ℚ)]

private def mixed_00100010 : ℚ := (-236263/262144:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half false true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((-3/4:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_001000.horizontal.Contains x := hx
  have hY : box_001000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_001000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ,
      (((((-3/4:ℚ):ℝ)≤x ∧ x≤((-11/16:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ))) ∨
      ((((-11/16:ℚ):ℝ)≤x ∧ x≤((-5/8:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((-3/4:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  rcases hr with hr | hr | hr
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P0.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P1.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_0P2.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution
