-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_11_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:51.965059+00:00
-- url     : https://prove2.me/submissions/35fd432d-3284-472c-97d3-90a2f675140a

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

namespace HlawkaCompactBox11Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-761823/4194304:ℚ), (330757/4194304:ℚ), (556877/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)],
  cornerProfileOf 1 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)],
  cornerProfileOf 1 ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)],
  cornerProfileOf 1 ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)] ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)],
  cornerProfileOf 1 ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)],
  cornerProfileOf 1 ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)] ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)],
  cornerProfileOf 1 ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)],
  cornerProfileOf 1 ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (4730007/8388608:ℚ) (4032893614610,4032893614638) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (12047209/8388608:ℚ) (17748049373132,17748049373204) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5822587/16777216:ℚ) (1868723461858,1868723461882) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (14211195/16777216:ℚ) (7686721869423,7686721869440) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (19343237/16777216:ℚ) (12530412108738,12530412108760) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4503887/16777216:ℚ) (1243874449231,1243874449251) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (20661937/16777216:ℚ) (13911106017299,13911106017333) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (12892495/16777216:ℚ) (6587298660296,6587298660317) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (216615/4194304:ℚ) (91242804810,91242804816) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2313767/4194304:ℚ) (3895294886080,3895294886108) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3977689/4194304:ℚ) (9193899906998,9193899907006) (by decide +kernel)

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

private def pw16 := cornerPower qLo qHi (28265/1048576:ℚ) (32556494458,32556494462) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1076841/1048576:ℚ) (10430592115278,10430592115284) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1020311/1048576:ℚ) (9576144792732,9576144792737) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (4089667/16777216:ℚ) (1067498686726,1067498686745) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (4298941/16777216:ℚ) (1155364698546,1155364698566) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (12478275/16777216:ℚ) (6255020707521,6255020707543) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (12687549/16777216:ℚ) (6422102328457,6422102328479) (by decide +kernel)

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

private def pw23 := cornerPower qLo qHi (8007747/33554432:ℚ) (1032223280133,1032223280152) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33173571/33554432:ℚ) (9820696344310,9820696344314) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (33935293/33554432:ℚ) (10180498146955,10180498146959) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (1904507/33554432:ℚ) (105971363738,105971363745) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (23261317/33554432:ℚ) (5595098721147,5595098721172) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (27070331/33554432:ℚ) (7115283703402,7115283703421) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (14872709/33554432:ℚ) (2753835221829,2753835221856) (by decide +kernel)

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

private def pw32 := cornerPower qLo qHi (273145/2097152:ℚ) (395305720673,395305720685) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2370297/2097152:ℚ) (12141629766201,12141629766220) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (1824007/2097152:ℚ) (8015781502427,8015781502442) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (762905/8388608:ℚ) (223720733259,223720733268) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (7054361/8388608:ℚ) (7599057886617,7599057886634) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7625703/8388608:ℚ) (8597391057544,8597391057556) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2860057/8388608:ℚ) (1816866065339,1816866065363) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (585807/33554432:ℚ) (16354727713,16354727717) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32968625/33554432:ℚ) (9724707145515,9724707145520) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (25751631/33554432:ℚ) (6573796352404,6573796352426) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7802801/33554432:ℚ) (990666025180,990666025198) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := pw30.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_leaf box_001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half false true

private def pw45 := cornerPower qLo qHi (2770967/16777216:ℚ) (575995364518,575995364532) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (14006249/16777216:ℚ) (7511765568620,7511765568637) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (11159575/16777216:ℚ) (5240191262674,5240191262700) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (5617641/16777216:ℚ) (1765549281572,1765549281596) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw45,pw46,pw47,pw48]⟩

private def gap5Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_leaf box_001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw49 := cornerPower qLo qHi (11816761/33554432:ℚ) (1912552936125,1912552936150) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (13349063/33554432:ℚ) (2320282814100,2320282814126) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (20205369/33554432:ℚ) (4475685259150,4475685259177) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (21737671/33554432:ℚ) (5025463405728,5025463405754) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw49,pw50,pw51,pw52]⟩

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw53 := cornerPower qLo qHi (7446441/67108864:ℚ) (306639753694,306639753705) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (51273815/67108864:ℚ) (6527439250348,6527439250370) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (49389481/67108864:ℚ) (6151336633916,6151336633939) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (26107991/67108864:ℚ) (2239521203881,2239521203907) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (3430317/16777216:ℚ) (807885124418,807885124435) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (9152595/16777216:ℚ) (3827158623755,3827158623783) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (11818925/16777216:ℚ) (5739324274400,5739324274424) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw57,pw58,pw59,pw58]⟩

private def pw60 := cornerPower qLo qHi (17358695/67108864:ℚ) (1172763552829,1172763552849) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (41361561/67108864:ℚ) (4643739829148,4643739829175) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (42524519/67108864:ℚ) (4852379659863,4852379659889) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (32972953/67108864:ℚ) (3242243541369,3242243541396) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw65.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half false false

private def pw66 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1550321/8388608:ℚ) (688330935521,688330935536) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (5789711/8388608:ℚ) (5556082822045,5556082822069) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (5744625/8388608:ℚ) (5487663122522,5487663122548) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (3692559/8388608:ℚ) (2723822913304,2723822913331) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw66,pw30,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (16039995/67108864:ℚ) (1034727257226,1034727257245) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (51068869/67108864:ℚ) (6486134752772,6486134752794) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (41205819/67108864:ℚ) (4616056590610,4616056590637) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (25903045/67108864:ℚ) (2211721459315,2211721459341) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw66,pw15,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-3/8:ℚ) pw75.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw75 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := pw64.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111010 : CornerCheck form profiles criticalQ box_00111010 :=
  cornerCheck_leaf box_00111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt11 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111011 : RayRectangle := box_0011101.half false true

private def pw76 := cornerPower qLo qHi (10498061/33554432:ℚ) (1585489083778,1585489083800) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (23056371/33554432:ℚ) (5517167778838,5517167778863) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (18886669/33554432:ℚ) (4021629347724,4021629347751) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (14667763/33554432:ℚ) (2693932159252,2693932159279) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw76,pw77,pw78,pw79]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (-3/8:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111011 : CornerCheck form profiles criticalQ box_00111011 :=
  cornerCheck_leaf box_00111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_split box_0011101 false check_00111010 check_00111011

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw80 := cornerPower qLo qHi (27270949/67108864:ℚ) (2399680608398,2399680608424) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (31449307/67108864:ℚ) (3008013521116,3008013521143) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (35659557/67108864:ℚ) (3670819641039,3670819641067) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (39837915/67108864:ℚ) (4375548314629,4375548314656) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw80,pw81,pw82,pw83]⟩

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt15 pt12 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw84 := cornerPower qLo qHi (38354817/134217728:ℚ) (1373397650205,1373397650226) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (87474303/134217728:ℚ) (5073514261674,5073514261700) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (80297857/134217728:ℚ) (4429813786526,4429813786554) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (62308479/134217728:ℚ) (2963405381884,2963405381912) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw13,pw64,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (11157411/33554432:ℚ) (1746193599461,1746193599485) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (18202717/33554432:ℚ) (3793257159998,3793257160026) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (19546019/33554432:ℚ) (4246417142304,4246417142332) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw88,pw89,pw90,pw89]⟩

private def pw91 := cornerPower qLo qHi (48267071/134217728:ℚ) (1977082260590,1977082260614) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (77562049/134217728:ℚ) (4192995197707,4192995197735) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (73432895/134217728:ℚ) (3844747628170,3844747628197) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (69173441/134217728:ℚ) (3497325446161,3497325446189) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw30,pw64,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw96.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_leaf box_001111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw97 := cornerPower qLo qHi (25952249/67108864:ℚ) (2218384004519,2218384004544) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (41156615/67108864:ℚ) (4607323253084,4607323253111) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (34340857/67108864:ℚ) (3458003507107,3458003507135) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (32768007/67108864:ℚ) (3210360825664,3210360825692) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw97,pw98,pw99,pw100]⟩

private def gap11Cap : ℚ := pw95.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_leaf box_001111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw101 := cornerPower qLo qHi (58179325/134217728:ℚ) (2658234586455,2658234586481) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (67649795/134217728:ℚ) (3376018919387,3376018919415) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (66567933/134217728:ℚ) (3290848541450,3290848541477) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (76038403/134217728:ℚ) (4063196950824,4063196950852) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw64,![pw101,pw102,pw103,pw104]⟩

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw105 := cornerPower qLo qHi (26611599/67108864:ℚ) (2308375365132,2308375365158) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (36302961/67108864:ℚ) (3776348208115,3776348208143) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (35000207/67108864:ℚ) (3563825258050,3563825258078) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw105,pw106,pw107,pw106]⟩

private def pw108 := cornerPower qLo qHi (56860625/134217728:ℚ) (2563372700124,2563372700150) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (77357103/134217728:ℚ) (4175448409355,4175448409383) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (65249233/134217728:ℚ) (3188123290234,3188123290262) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (68968495/134217728:ℚ) (3480916584776,3480916584803) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw64,pw15,![pw108,pw109,pw110,pw111]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw112 := cornerPower qLo qHi (3863547/8388608:ℚ) (2926424074413,2926424074441) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (4525061/8388608:ℚ) (3759467153009,3759467153036) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw112,pw113,pw112,pw113]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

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

private def pw114 := cornerPower qLo qHi (5408367/16777216:ℚ) (1662444884878,1662444884902) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (13796975/16777216:ℚ) (7334653392731,7334653392750) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (19757457/16777216:ℚ) (12958359045806,12958359045831) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw114,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (4522897/8388608:ℚ) (3756617989649,3756617989677) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (328593/8388608:ℚ) (58871850630,58871850635) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (8060015/8388608:ℚ) (9386301088501,9386301088508) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw117,pw118,pw117,pw119]⟩

private def gap12Cap : ℚ := pw13.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw120 := cornerPower qLo qHi (5182247/8388608:ℚ) (4660908254094,4660908254121) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (11594969/8388608:ℚ) (16703733004085,16703733004146) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw120,pw120,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (14001921/16777216:ℚ) (7508086929607,7508086929624) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (5613313/16777216:ℚ) (1763393850087,1763393850110) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (19552511/16777216:ℚ) (12745958380170,12745958380194) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw122,pw123,pw123,pw124]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw125 := cornerPower qLo qHi (21729015/33554432:ℚ) (5022292022273,5022292022299) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3436809/33554432:ℚ) (270103265709,270103265719) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13340407/33554432:ℚ) (2317898606881,2317898606907) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (28602633/33554432:ℚ) (7764125627830,7764125627846) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw125,pw126,pw127,pw128]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw129 := cornerPower qLo qHi (2096611/4194304:ℚ) (3331970532710,3331970532738) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1049117/4194304:ℚ) (1112019850513,1112019850533) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3146269/4194304:ℚ) (6340086128430,6340086128452) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw129,pw130,pw129,pw131]⟩

private def pw132 := cornerPower qLo qHi (37183203/67108864:ℚ) (3922501957434,3922501957462) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (21537053/67108864:ℚ) (1650717049039,1650717049062) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (28794595/67108864:ℚ) (2615625442123,2615625442150) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (46702877/67108864:ℚ) (5629495077641,5629495077666) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw132,pw133,pw134,pw135]⟩

private def gap14Cap : ℚ := pw30.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt19 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw136 := cornerPower qLo qHi (8056769/16777216:ℚ) (3126770141431,3126770141459) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6623295/16777216:ℚ) (2292115764129,2292115764154) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (10817599/16777216:ℚ) (4987966800965,4987966800991) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw136,pw137,pw136,pw138]⟩

private def pw139 := cornerPower qLo qHi (68091579/134217728:ℚ) (3411029179873,3411029179900) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (57737541/134217728:ℚ) (2626312816599,2626312816626) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (59702971/134217728:ℚ) (2769415373579,2769415373606) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (82903365/134217728:ℚ) (4659786869970,4659786869997) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw30,pw64,![pw139,pw140,pw141,pw142]⟩

private def gap15Cap : ℚ := pw64.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt24 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw143 := cornerPower qLo qHi (15783863/33554432:ℚ) (3025985126119,3025985126146) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15673417/33554432:ℚ) (2992493837049,2992493837076) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (19867721/33554432:ℚ) (4357722993963,4357722993990) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw143,pw144,pw143,pw145]⟩

private def pw146 := cornerPower qLo qHi (66772879/134217728:ℚ) (3306921358102,3306921358130) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (67444849/134217728:ℚ) (3359822773697,3359822773725) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (58384271/134217728:ℚ) (2673091550592,2673091550619) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (75833457/134217728:ℚ) (4045852893613,4045852893640) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw64,pw15,![pw146,pw147,pw148,pw149]⟩

private def gap16Cap : ℚ := pw95.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_leaf box_0110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt27 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw150 := cornerPower qLo qHi (35864503/67108864:ℚ) (3704314209637,3704314209665) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (31244361/67108864:ℚ) (2977003802117,2977003802145) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (27475895/67108864:ℚ) (2428326621998,2428326622024) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (39632969/67108864:ℚ) (4339924543416,4339924543443) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw150,pw151,pw152,pw153]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw96.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw154 := cornerPower qLo qHi (20410315/33554432:ℚ) (4547851801740,4547851801768) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (13144117/33554432:ℚ) (2264075887343,2264075887369) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (12021707/33554432:ℚ) (1965393287791,1965393287815) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (21532725/33554432:ℚ) (4950573941448,4950573941475) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw154,pw155,pw156,pw157]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw65.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt39 pt34 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw158 := cornerPower qLo qHi (12683221/16777216:ℚ) (6418630466910,6418630466932) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (4093995/16777216:ℚ) (1069289787538,1069289787557) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (4294613/16777216:ℚ) (1153521653567,1153521653586) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (12482603/16777216:ℚ) (6258459646704,6258459646727) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw158,pw159,pw160,pw161]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt40 pt32 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw162 := cornerPower qLo qHi (4409837/4194304:ℚ) (10826621555556,10826621555565) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (215533/4194304:ℚ) (90521496453,90521496459) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (3978771/4194304:ℚ) (9197864053982,9197864053990) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw162,pw163,pw163,pw164]⟩

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt41 pt31 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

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

private def pw165 := cornerPower qLo qHi (732893/33554432:ℚ) (23325878357,23325878361) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (42675933/33554432:ℚ) (14639377155029,14639377155070) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (24432931/33554432:ℚ) (6048293593877,6048293593901) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw165,pw166,pw167,pw165]⟩

private def pw168 := cornerPower qLo qHi (2111617/16777216:ℚ) (374427493385,374427493396) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (18859903/16777216:ℚ) (12037799209662,12037799209680) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (10500225/16777216:ℚ) (4758021347360,4758021347387) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2082687/16777216:ℚ) (366329583939,366329583950) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw168,pw169,pw170,pw171]⟩

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_leaf box_100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt43 pt10 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100001 : RayRectangle := box_10000.half false true

private def pw172 := cornerPower qLo qHi (9179361/33554432:ℚ) (1281637672427,1281637672448) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (32763679/33554432:ℚ) (9629066365531,9629066365537) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (17567969/33554432:ℚ) (3585755119205,3585755119233) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (7597855/33554432:ℚ) (949742445534,949742445552) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw172,pw173,pw174,pw175]⟩

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_leaf box_100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt44 pt11 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 false check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw176 := cornerPower qLo qHi (1452267/16777216:ℚ) (206872359435,206872359444) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (23713557/16777216:ℚ) (17305458212978,17305458213045) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (9840875/16777216:ℚ) (4293249142830,4293249142858) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw176,pw177,pw178,pw176]⟩

private def pw179 := cornerPower qLo qHi (3204197/8388608:ℚ) (2175364959401,2175364959426) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (9378715/8388608:ℚ) (11934298137428,11934298137445) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (990107/8388608:ℚ) (338175768214,338175768225) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw179,pw180,pw179,pw181]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half false false

private def pw182 := cornerPower qLo qHi (14721295/67108864:ℚ) (903177311464,903177311482) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (60776177/67108864:ℚ) (8546196955810,8546196955822) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (39887119/67108864:ℚ) (4384116958951,4384116958978) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (18833137/67108864:ℚ) (1334525872825,1334525872846) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (9838711/33554432:ℚ) (1430584301597,1430584301619) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (27910025/33554432:ℚ) (7468259135398,7468259135416) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (18227319/33554432:ℚ) (3801386159325,3801386159352) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (11132809/33554432:ℚ) (1740094887731,1740094887755) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw66,pw30,![pw186,pw187,pw188,pw189]⟩

private theorem check_10010000 : CornerCheck form profiles criticalQ box_10010000 :=
  cornerCheck_leaf box_10010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt48 pt17 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_10010001 : RayRectangle := box_1001000.half false true

private def pw190 := cornerPower qLo qHi (24633549/67108864:ℚ) (2042398454067,2042398454092) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (50863923/67108864:ℚ) (6444927105222,6444927105244) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (33022157/67108864:ℚ) (3249915330579,3249915330606) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (25698099/67108864:ℚ) (2184050082530,2184050082555) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw190,pw191,pw192,pw193]⟩

private theorem check_10010001 : CornerCheck form profiles criticalQ box_10010001 :=
  cornerCheck_leaf box_10010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt49 pt18 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_split box_1001000 false check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw194 := cornerPower qLo qHi (220867/524288:ℚ) (2540639982731,2540639982757) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (434493/524288:ℚ) (7424846041604,7424846041622) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (172349/524288:ℚ) (1714777182126,1714777182149) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw194,pw195,pw194,pw196]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt45 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half false false

private def pw197 := cornerPower qLo qHi (45629671/134217728:ℚ) (1808614199308,1808614199332) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (96976665/134217728:ℚ) (5974398830719,5974398830743) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (70795495/134217728:ℚ) (3628195371527,3628195371555) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (55033625/134217728:ℚ) (2434060816500,2434060816527) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw64,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (46948371/134217728:ℚ) (1892156173165,1892156173189) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (87269357/134217728:ℚ) (5054686918946,5054686918972) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (72114195/134217728:ℚ) (3735892379294,3735892379321) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (62103533/134217728:ℚ) (2947971180743,2947971180770) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw201,pw15,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (25292899/67108864:ℚ) (2129720281333,2129720281358) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (46010269/67108864:ℚ) (5497748136213,5497748136238) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (33681507/67108864:ℚ) (3353363681510,3353363681538) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (29233053/67108864:ℚ) (2679032474937,2679032474963) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw201,pw64,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-3/16:ℚ) pw210.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw210 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010000 : CornerCheck form profiles criticalQ box_1001010000 :=
  cornerCheck_leaf box_1001010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1001010001 : RayRectangle := box_100101000.half false true

private def box_10010100010 : RayRectangle := box_1001010001.half true false

private def pw211 := cornerPower qLo qHi (97534169/268435456:ℚ) (2009642420075,2009642420100) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (179289895/268435456:ℚ) (5274500391137,5274500391163) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (139477209/268435456:ℚ) (3542722238616,3542722238644) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (120569639/268435456:ℚ) (2812315204141,2812315204168) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw201,pw95,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (107446423/268435456:ℚ) (2342841798561,2342841798587) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (169377641/268435456:ℚ) (4819846179678,4819846179705) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (132612247/268435456:ℚ) (3270358299892,3270358299920) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (127434601/268435456:ℚ) (3070304128423,3070304128451) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw30,pw95,![pw215,pw216,pw217,pw218]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (-3/16:ℚ) (-1/8:ℚ) pw65.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap22Cap : ℚ := pw219.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw219 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010100010 : CornerCheck form profiles criticalQ box_10010100010 :=
  cornerCheck_leaf box_10010100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt55 pt23 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_10010100011 : RayRectangle := box_1001010001.half true true

private def pw220 := cornerPower qLo qHi (55541925/134217728:ℚ) (2469789131959,2469789131985) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (87064411/134217728:ℚ) (5035885422421,5035885422447) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (63930533/134217728:ℚ) (3086605385717,3086605385745) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (61898587/134217728:ℚ) (2932566745347,2932566745374) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw30,pw64,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw224.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw224 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010100011 : CornerCheck form profiles criticalQ box_10010100011 :=
  cornerCheck_leaf box_10010100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1001010001 : CornerCheck form profiles criticalQ box_1001010001 :=
  cornerCheck_split box_1001010001 true check_10010100010 check_10010100011

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_split box_100101000 false check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def box_1001010010 : RayRectangle := box_100101001.half false false

private def pw225 := cornerPower qLo qHi (54223225/134217728:ℚ) (2377496393743,2377496393769) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (96771719/134217728:ℚ) (5954399438468,5954399438491) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (62611833/134217728:ℚ) (2986305103334,2986305103361) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (54828679/134217728:ℚ) (2419709616880,2419709616906) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw201,pw30,![pw225,pw226,pw227,pw228]⟩

private theorem check_1001010010 : CornerCheck form profiles criticalQ box_1001010010 :=
  cornerCheck_leaf box_1001010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt50 pt54 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010011 : RayRectangle := box_100101001.half false true

private def pw229 := cornerPower qLo qHi (7397419/16777216:ℚ) (2731017275781,2731017275808) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (11476949/16777216:ℚ) (5478353777328,5478353777353) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (7282645/16777216:ℚ) (2664163311414,2664163311441) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw229,pw230,pw229,pw231]⟩

private theorem check_1001010011 : CornerCheck form profiles criticalQ box_1001010011 :=
  cornerCheck_leaf box_1001010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_split box_100101001 false check_1001010010 check_1001010011

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw232 := cornerPower qLo qHi (117358677/268435456:ℚ) (2694535233585,2694535233612) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (159465387/268435456:ℚ) (4380498815056,4380498815084) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (125747285/268435456:ℚ) (3006120951362,3006120951389) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (134299563/268435456:ℚ) (3336555176345,3336555176373) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw64,pw95,![pw232,pw233,pw234,pw235]⟩

private theorem check_10010101000 : CornerCheck form profiles criticalQ box_10010101000 :=
  cornerCheck_leaf box_10010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt56 pt26 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw236 := cornerPower qLo qHi (15124513/33554432:ℚ) (2828097757256,2828097757283) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (20527071/33554432:ℚ) (4589154672990,4589154673017) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (16332767/33554432:ℚ) (3194463111723,3194463111751) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw236,pw237,pw236,pw238]⟩

private theorem check_10010101001 : CornerCheck form profiles criticalQ box_10010101001 :=
  cornerCheck_leaf box_10010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw239 := cornerPower qLo qHi (118677377/268435456:ℚ) (2742680812097,2742680812124) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (149758079/268435456:ℚ) (3965444351350,3965444351377) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (127065985/268435456:ℚ) (3056239784481,3056239784509) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (141369471/268435456:ℚ) (3619202752302,3619202752330) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw95,pw15,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (30578701/67108864:ℚ) (2877105888135,2877105888162) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (38627315/67108864:ℚ) (4166685202979,4166685203007) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (34433011/67108864:ℚ) (3472722838729,3472722838757) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw243,pw244,pw243,pw245]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw224.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw224 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def pw246 := cornerPower qLo qHi (127270931/268435456:ℚ) (3064056446572,3064056446600) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (149553133/268435456:ℚ) (3956846575143,3956846575171) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (118882323/268435456:ℚ) (2750191591691,2750191591718) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (141164525/268435456:ℚ) (3610890255429,3610890255457) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw15,pw95,![pw246,pw247,pw248,pw249]⟩

private def gap25Cap : ℚ := pw219.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw219 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_leaf box_100101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt27 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw250 := cornerPower qLo qHi (125952231/268435456:ℚ) (3013890095890,3013890095918) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (159260441/268435456:ℚ) (4371579073658,4371579073686) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (117563623/268435456:ℚ) (2701997123070,2701997123097) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (134094617/268435456:ℚ) (3328488619035,3328488619062) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw95,pw64,![pw250,pw251,pw252,pw253]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw254 := cornerPower qLo qHi (65454179/134217728:ℚ) (3204009370572,3204009370599) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (77152157/134217728:ℚ) (4157928793453,4157928793480) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (57065571/134217728:ℚ) (2578032091204,2578032091231) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (68763549/134217728:ℚ) (3464536221642,3464536221669) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw15,pw64,![pw254,pw255,pw256,pw257]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_leaf box_100101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw258 := cornerPower qLo qHi (64135479/134217728:ℚ) (3102303159155,3102303159182) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (86859465/134217728:ℚ) (5017109797331,5017109797357) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (55746871/134217728:ℚ) (2484249042312,2484249042338) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (61693641/134217728:ℚ) (2917192116560,2917192116587) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw64,pw30,![pw258,pw259,pw260,pw261]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt59 pt61 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw262 := cornerPower qLo qHi (133227085/268435456:ℚ) (3294422949581,3294422949608) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (168762803/268435456:ℚ) (4792145193998,4792145194025) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (108061261/268435456:ℚ) (2364125951653,2364125951679) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (126819763/268435456:ℚ) (3046858599728,3046858599755) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw95,pw30,![pw262,pw263,pw264,pw265]⟩

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_leaf box_10010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def pw266 := cornerPower qLo qHi (34545803/67108864:ℚ) (3490769967288,3490769967316) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (40951669/67108864:ℚ) (4571012601374,4571012601401) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (26157195/67108864:ℚ) (2246214505397,2246214505422) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (32563061/67108864:ℚ) (3178594544152,3178594544180) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw266,pw267,pw268,pw269]⟩

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_leaf box_10010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt68 pt66 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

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

private def pw270 := cornerPower qLo qHi (52904525/134217728:ℚ) (2286507424922,2286507424947) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (106479027/134217728:ℚ) (6928491095131,6928491095151) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (61293133/134217728:ℚ) (2887233022948,2887233022975) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (47758771/134217728:ℚ) (1944184132208,1944184132233) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw201,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (62816779/134217728:ℚ) (3001812953315,3001812953343) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (96566773/134217728:ℚ) (5934424807152,5934424807176) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (54428171/134217728:ℚ) (2391754851399,2391754851425) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (54623733/134217728:ℚ) (2405389762664,2405389762690) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw30,pw201,![pw274,pw275,pw276,pw277]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw65.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101100 : CornerCheck form profiles criticalQ box_100101100 :=
  cornerCheck_leaf box_100101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt70 pt59 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_100101101 : RayRectangle := box_10010110.half true true

private def pw278 := cornerPower qLo qHi (33227103/67108864:ℚ) (3281942016655,3281942016682) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (50658977/67108864:ℚ) (6403816469471,6403816469493) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (24838495/67108864:ℚ) (2069396121073,2069396121098) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (25493153/67108864:ℚ) (2156507497440,2156507497465) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw278,pw279,pw280,pw281]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw210.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw210 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101101 : CornerCheck form profiles criticalQ box_100101101 :=
  cornerCheck_leaf box_100101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt51 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_split box_10010110 true check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def pw282 := cornerPower qLo qHi (33886453/67108864:ℚ) (3385761752821,3385761752849) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (45805323/67108864:ℚ) (5458984725591,5458984725616) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (25497845/67108864:ℚ) (2157136609184,2157136609209) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (29028107/67108864:ℚ) (2649324713198,2649324713225) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw64,pw201,![pw282,pw283,pw284,pw285]⟩

private theorem check_1001011100 : CornerCheck form profiles criticalQ box_1001011100 :=
  cornerCheck_leaf box_1001011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt71 pt67 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw286 := cornerPower qLo qHi (71410333/134217728:ℚ) (3678263940113,3678263940141) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (96361827/134217728:ℚ) (5914474958570,5914474958594) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (46244509/134217728:ℚ) (1847392014684,1847392014708) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (54418787/134217728:ℚ) (2391101302613,2391101302639) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw64,pw13,![pw286,pw287,pw288,pw289]⟩

private theorem check_1001011101 : CornerCheck form profiles criticalQ box_1001011101 :=
  cornerCheck_leaf box_1001011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw290 := cornerPower qLo qHi (72729033/134217728:ℚ) (3786502066815,3786502066843) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (86654519/134217728:ℚ) (4998360068996,4998360069022) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (47563209/134217728:ℚ) (1931581334240,1931581334265) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (61488695/134217728:ℚ) (2901847335439,2901847335466) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw201,![pw290,pw291,pw292,pw293]⟩

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt73 pt69 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def pw294 := cornerPower qLo qHi (19091615/33554432:ℚ) (4091016528879,4091016528907) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (22851425/33554432:ℚ) (5439641004485,5439641004511) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (10703007/33554432:ℚ) (1634826762538,1634826762560) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (14462817/33554432:ℚ) (2634516725026,2634516725052) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw294,pw295,pw296,pw297]⟩

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_leaf box_1001011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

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

private def pw298 := cornerPower qLo qHi (17772915/33554432:ℚ) (3652281584501,3652281584529) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (32558733/33554432:ℚ) (9533774907274,9533774907280) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (9384307/33554432:ℚ) (1327286477960,1327286477981) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (7392909/33554432:ℚ) (909459581379,909459581397) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw298,pw299,pw300,pw301]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt51 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw302 := cornerPower qLo qHi (31908403/67108864:ℚ) (3077907187879,3077907187906) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (60366285/67108864:ℚ) (8455023246419,8455023246432) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (23519795/67108864:ℚ) (1897986426343,1897986426367) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (18423245/67108864:ℚ) (1288784319696,1288784319717) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw13,pw66,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (18432265/33554432:ℚ) (3869353662570,3869353662597) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (27705079/33554432:ℚ) (7381526429842,7381526429860) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (10043657/33554432:ℚ) (1478102952210,1478102952232) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (10927863/33554432:ℚ) (1689596690375,1689596690398) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw30,pw66,![pw306,pw307,pw308,pw309]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011100 : CornerCheck form profiles criticalQ box_10011100 :=
  cornerCheck_leaf box_10011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt78 pt72 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_10011101 : RayRectangle := box_1001110.half true true

private def pw310 := cornerPower qLo qHi (40501957/67108864:ℚ) (4491708619491,4491708619518) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (60161339/67108864:ℚ) (8409571860678,8409571860691) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (15336133/67108864:ℚ) (963690474135,963690474153) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (18218299/67108864:ℚ) (1266135007620,1266135007640) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw310,pw311,pw312,pw313]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw75.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw75 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011101 : CornerCheck form profiles criticalQ box_10011101 :=
  cornerCheck_leaf box_10011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt77 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw314 := cornerPower qLo qHi (78685187/134217728:ℚ) (4289635666322,4289635666350) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (105864189/134217728:ℚ) (6865188777689,6865188777709) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (36742147/134217728:ℚ) (1283004604571,1283004604592) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (47143933/134217728:ℚ) (1904663612267,1904663612291) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw64,pw66,![pw314,pw315,pw316,pw317]⟩

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt79 pt74 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half true false

private def pw318 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4690485/8388608:ℚ) (3979615480956,3979615480983) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (6319563/8388608:ℚ) (6383297581827,6383297581849) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (2593333/8388608:ℚ) (1555736390210,1555736390233) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (3173835/8388608:ℚ) (2142784635567,2142784635593) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw64,pw318,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (80003887/134217728:ℚ) (4404137157664,4404137157691) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (96156881/134217728:ℚ) (5894549914583,5894549914607) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (38060847/134217728:ℚ) (1356751159503,1356751159524) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (54213841/134217728:ℚ) (2376844285742,2376844285768) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw318,![pw323,pw324,pw325,pw326]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw31.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111010 : CornerCheck form profiles criticalQ box_1001111010 :=
  cornerCheck_leaf box_1001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt82 pt76 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001111011 : RayRectangle := box_100111101.half true true

private def pw327 := cornerPower qLo qHi (41820657/67108864:ℚ) (4725699258941,4725699258967) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (50454031/67108864:ℚ) (6362803008217,6362803008240) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (16654833/67108864:ℚ) (1098292258017,1098292258037) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (25288207/67108864:ℚ) (2129094132771,2129094132797) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw15,pw66,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw331.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw331 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011 : CornerCheck form profiles criticalQ box_1001111011 :=
  cornerCheck_leaf box_1001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt81 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_split box_100111101 true check_1001111010 check_1001111011

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw332 := cornerPower qLo qHi (85960041/134217728:ℚ) (4935017820955,4935017820982) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (115366551/134217728:ℚ) (7867204808488,7867204808504) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (27239785/134217728:ℚ) (798445234833,798445234850) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (39869079/134217728:ℚ) (1460324886592,1460324886614) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw64,pw3,![pw332,pw333,pw334,pw335]⟩

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt81 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def pw336 := cornerPower qLo qHi (162326501/268435456:ℚ) (4505720278304,4505720278331) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (206772251/268435456:ℚ) (6612234817981,6612234818002) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (70051813/268435456:ℚ) (1189324559298,1189324559318) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (97720347/268435456:ℚ) (2015725894541,2015725894565) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw95,pw66,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (176876209/268435456:ℚ) (5162399608025,5162399608051) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (225776975/268435456:ℚ) (7601054669026,7601054669043) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (51047089/268435456:ℚ) (720194548419,720194548435) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (83170639/268435456:ℚ) (1561206623752,1561206623775) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw95,pw3,![pw340,pw341,pw342,pw343]⟩

private theorem check_1001111110 : CornerCheck form profiles criticalQ box_1001111110 :=
  cornerCheck_leaf box_1001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def pw344 := cornerPower qLo qHi (11364521/16777216:ℚ) (5393539434577,5393539434602) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (13801303/16777216:ℚ) (7338300443462,7338300443480) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (2975913/16777216:ℚ) (644963586906,644963586921) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (5412695/16777216:ℚ) (1664553945055,1664553945078) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw344,pw345,pw346,pw347]⟩

private theorem check_1001111111 : CornerCheck form profiles criticalQ box_1001111111 :=
  cornerCheck_leaf box_1001111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 false check_100111110 check_100111111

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

private def pw348 := cornerPower qLo qHi (2544847/8388608:ℚ) (1509887855062,1509887855084) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (14232369/8388608:ℚ) (23114646336052,23114646336186) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw348,pw349,pw348,pw348]⟩

private def pw350 := cornerPower qLo qHi (10045821/16777216:ℚ) (4435823246453,4435823246481) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (23508611/16777216:ℚ) (17069005487631,17069005487696) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1657213/16777216:ℚ) (255018284472,255018284482) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw350,pw351,pw352,pw352]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt89 pt47 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw353 := cornerPower qLo qHi (16454215/33554432:ℚ) (3232193389360,3232193389388) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (42266041/33554432:ℚ) (14417146157604,14417146157642) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (8065607/33554432:ℚ) (1044069414393,1044069414412) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (323001/33554432:ℚ) (6365758663,6365758667) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (10705171/16777216:ℚ) (4906052058042,4906052058069) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (18654957/16777216:ℚ) (11831127295379,11831127295396) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (2316563/16777216:ℚ) (433639797348,433639797360) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1877741/16777216:ℚ) (310861685272,310861685282) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw357,pw358,pw359,pw360]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt91 pt77 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw361 := cornerPower qLo qHi (25047769/33554432:ℚ) (6291296115304,6291296115326) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (42061095/33554432:ℚ) (14306501770047,14306501770085) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (118055/33554432:ℚ) (1291314962,1291314965) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw361,pw362,pw363,pw363]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt90 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def box_10111000 : RayRectangle := box_1011100.half true false

private def pw364 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (39183257/67108864:ℚ) (4262132882646,4262132882673) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (69868647/67108864:ℚ) (10659595395982,10659595395990) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (14017433/67108864:ℚ) (835697181321,835697181338) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (11148391/67108864:ℚ) (581318890879,581318890893) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw13,pw364,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (5517423/8388608:ℚ) (5147665715865,5147665715891) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (8114065/8388608:ℚ) (9486260458145,9486260458151) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (1323119/8388608:ℚ) (535446213643,535446213656) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (1822609/8388608:ℚ) (889560692105,889560692122) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw30,pw364,![pw369,pw370,pw371,pw372]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111000 : CornerCheck form profiles criticalQ box_10111000 :=
  cornerCheck_leaf box_10111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt94 pt80 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_10111001 : RayRectangle := box_1011100.half true true

private def pw373 := cornerPower qLo qHi (47776811/67108864:ℚ) (5836044676228,5836044676252) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (69663701/67108864:ℚ) (10610079582677,10610079582685) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (5833771/67108864:ℚ) (208268419837,208268419845) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (10943445/67108864:ℚ) (564472252657,564472252671) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw30,pw35,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw377.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw377 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111001 : CornerCheck form profiles criticalQ box_10111001 :=
  cornerCheck_leaf box_10111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_split box_1011100 true check_10111000 check_10111001

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def box_101110100 : RayRectangle := box_10111010.half false false

private def pw378 := cornerPower qLo qHi (93234895/134217728:ℚ) (5613182590146,5613182590170) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (124868913/134217728:ℚ) (8918721984085,8918721984094) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (17737423/134217728:ℚ) (404525379137,404525379149) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (32594225/134217728:ℚ) (1061139130923,1061139130942) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw64,pw364,![pw378,pw379,pw380,pw381]⟩

private theorem check_101110100 : CornerCheck form profiles criticalQ box_101110100 :=
  cornerCheck_leaf box_101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt95 pt85 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_101110101 : RayRectangle := box_10111010.half false true

private def box_1011101010 : RayRectangle := box_101110101.half false false

private def pw382 := cornerPower qLo qHi (191425917/268435456:ℚ) (5851476506223,5851476506247) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (244781699/268435456:ℚ) (8639824529527,8639824529538) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (32042365/268435456:ℚ) (344268146470,344268146481) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (68620931/268435456:ℚ) (1151051424952,1151051424972) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw95,pw364,![pw382,pw383,pw384,pw385]⟩

private theorem check_1011101010 : CornerCheck form profiles criticalQ box_1011101010 :=
  cornerCheck_leaf box_1011101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt97 pt87 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1011101011 : RayRectangle := box_101110101.half false true

private def pw386 := cornerPower qLo qHi (49095511/67108864:ℚ) (6093407144388,6093407144412) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (59956393/67108864:ℚ) (8364210957533,8364210957546) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (7152471/67108864:ℚ) (287675758948,287675758958) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (18013353/67108864:ℚ) (1243634252491,1243634252511) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw15,pw364,![pw386,pw387,pw388,pw389]⟩

private theorem check_1011101011 : CornerCheck form profiles criticalQ box_1011101011 :=
  cornerCheck_leaf box_1011101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt98 pt88 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_101110101 : CornerCheck form profiles criticalQ box_101110101 :=
  cornerCheck_split box_101110101 false check_1011101010 check_1011101011

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_split box_10111010 false check_101110100 check_101110101

private def box_10111011 : RayRectangle := box_1011101.half true true

private def box_101110110 : RayRectangle := box_10111011.half false false

private def pw390 := cornerPower qLo qHi (100509749/134217728:ℚ) (6323041383260,6323041383283) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (134371275/134217728:ℚ) (10018138263762,10018138263765) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (8235061/134217728:ℚ) (119894345304,119894345311) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (25319371/134217728:ℚ) (711084749762,711084749778) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw64,pw35,![pw390,pw391,pw392,pw393]⟩

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt96 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half false true

private def pw394 := cornerPower qLo qHi (26366469/33554432:ℚ) (6824293944011,6824293944031) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (32353787/33554432:ℚ) (9438833681685,9438833681692) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1200645/33554432:ℚ) (51005008664,51005008669) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (7187963/33554432:ℚ) (869824746953,869824746971) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw394,pw395,pw396,pw397]⟩

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt100 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 false check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw398 := cornerPower qLo qHi (55051665/67108864:ℚ) (7305976662602,7305976662620) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (79166063/67108864:ℚ) (12993782060578,12993782060604) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (3668591/67108864:ℚ) (99846443010,99846443016) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw398,pw399,pw400,pw400]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt93 pt96 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw401 := cornerPower qLo qHi (115059457/134217728:ℚ) (7834038854693,7834038854709) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (153375999/134217728:ℚ) (12355054021767,12355054021787) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (10769663/134217728:ℚ) (183443686883,183443686891) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw64,pw0,![pw401,pw402,pw403,pw403]⟩

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt102 pt100 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def box_101111110 : RayRectangle := box_10111111.half true false

private def pw404 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (107784603/134217728:ℚ) (7063619859056,7063619859076) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (143873637/134217728:ℚ) (11164015776617,11164015776628) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1267301/134217728:ℚ) (6173930216,6173930219) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (18044517/134217728:ℚ) (415682034217,415682034229) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw64,pw404,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (56370365/67108864:ℚ) (7585292121542,7585292121559) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (69458755/67108864:ℚ) (10560648908981,10560648908988) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2349891/67108864:ℚ) (49285492474,49285492479) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (10738499/67108864:ℚ) (547809170122,547809170136) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw15,pw404,![pw409,pw410,pw411,pw412]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw44.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111110 : CornerCheck form profiles criticalQ box_101111110 :=
  cornerCheck_leaf box_101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_101111111 : RayRectangle := box_10111111.half true true

private def pw413 := cornerPower qLo qHi (3750487/4194304:ℚ) (8375578641942,8375578641955) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (4638121/4194304:ℚ) (11728287435184,11728287435200) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (443817/4194304:ℚ) (284406072256,284406072266) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw413,pw414,pw415,pw415]⟩

private def pw416 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw416.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw416 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111111 : CornerCheck form profiles criticalQ box_101111111 :=
  cornerCheck_leaf box_101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt103 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap37Cap)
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

private def pw417 := cornerPower qLo qHi (137183185/268435456:ℚ) (3450814565255,3450814565283) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (139640879/268435456:ℚ) (3549313536432,3549313536460) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (112017361/268435456:ℚ) (2502766219515,2502766219542) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (148029487/268435456:ℚ) (3893143721758,3893143721786) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw64,pw95,![pw417,pw418,pw419,pw420]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt64 pt38 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw421 := cornerPower qLo qHi (66113529/134217728:ℚ) (3255315270267,3255315270294) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (72298503/134217728:ℚ) (3751037096975,3751037097003) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (57724921/134217728:ℚ) (2625403031646,2625403031672) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw421,pw422,pw423,pw422]⟩

private def pw424 := cornerPower qLo qHi (135864485/268435456:ℚ) (3398386799351,3398386799379) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (149348187/268435456:ℚ) (3948255688380,3948255688408) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (110698661/268435456:ℚ) (2456229093364,2456229093390) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (140959579/268435456:ℚ) (3602584815052,3602584815079) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw95,pw64,![pw424,pw425,pw426,pw427]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt66 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw428 := cornerPower qLo qHi (35205153/67108864:ℚ) (3596957191594,3596957191622) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (36098015/67108864:ℚ) (3742614027426,3742614027454) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (26816545/67108864:ℚ) (2336615711121,2336615711147) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw428,pw429,pw430,pw429]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt107 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw431 := cornerPower qLo qHi (75366433/134217728:ℚ) (4006432244404,4006432244432) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (67239903/134217728:ℚ) (3343655391718,3343655391745) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (50200609/134217728:ℚ) (2104074407509,2104074407534) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (75628511/134217728:ℚ) (4028536234123,4028536234150) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw30,pw64,![pw431,pw432,pw433,pw434]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt110 pt39 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw435 := cornerPower qLo qHi (143139339/268435456:ℚ) (3691280593492,3691280593519) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (158850549/268435456:ℚ) (4353759730289,4353759730316) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (101196299/268435456:ℚ) (2130544540277,2130544540302) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (133684725/268435456:ℚ) (3312377134762,3312377134790) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw95,pw30,![pw435,pw436,pw437,pw438]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt69 pt109 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw439 := cornerPower qLo qHi (74047733/134217728:ℚ) (3895894360351,3895894360379) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (76947211/134217728:ℚ) (4140436379934,4140436379961) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (48881909/134217728:ℚ) (2017147311837,2017147311862) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (68558603/134217728:ℚ) (3448184391981,3448184392009) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw64,pw30,![pw439,pw440,pw441,pw442]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt112 pt110 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw443 := cornerPower qLo qHi (19750965/33554432:ℚ) (4317203683750,4317203683777) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (17997771/33554432:ℚ) (3725788864247,3725788864275) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (11362357/33554432:ℚ) (1797303911001,1797303911025) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw443,pw444,pw445,pw444]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt113 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw446 := cornerPower qLo qHi (44458057/67108864:ℚ) (5206694456522,5206694456548) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (31039415/67108864:ℚ) (2946112841131,2946112841158) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (19292233/67108864:ℚ) (1386453922264,1386453922286) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (39428023/67108864:ℚ) (4304408368034,4304408368061) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw446,pw447,pw448,pw449]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt114 pt40 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw450 := cornerPower qLo qHi (9710645/16777216:ℚ) (4203548599407,4203548599434) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (10212299/16777216:ℚ) (4552897065745,4552897065772) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (5516341/16777216:ℚ) (1715355268812,1715355268836) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (8115147/16777216:ℚ) (3162755160985,3162755161012) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw64,pw201,![pw450,pw451,pw452,pw453]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt75 pt113 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw454 := cornerPower qLo qHi (81322587/134217728:ℚ) (4519748037010,4519748037037) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (86449573/134217728:ℚ) (4979636262817,4979636262844) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (39379547/134217728:ℚ) (1432007821907,1432007821928) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (61283749/134217728:ℚ) (2886532443234,2886532443261) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw64,pw13,![pw454,pw455,pw456,pw457]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw458 := cornerPower qLo qHi (43139357/67108864:ℚ) (4964046466882,4964046466908) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (40746723/67108864:ℚ) (4534808093712,4534808093739) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (17973533/67108864:ℚ) (1239279761555,1239279761576) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (32358115/67108864:ℚ) (3146945000423,3146945000451) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw458,pw459,pw460,pw461]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt117 pt114 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw462 := cornerPower qLo qHi (12023871/16777216:ℚ) (5897862164350,5897862164374) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (8947649/16777216:ℚ) (3692222557275,3692222557303) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (3635263/16777216:ℚ) (885713311359,885713311376) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw462,pw463,pw464,pw463]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw465 := cornerPower qLo qHi (54370311/67108864:ℚ) (7163178722966,7163178722985) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (21127161/67108864:ℚ) (1601201214717,1601201214740) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (12427271/67108864:ℚ) (690505174203,690505174219) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (46292985/67108864:ℚ) (5551386879535,5551386879560) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw465,pw466,pw467,pw468]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt115 pt41 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw469 := cornerPower qLo qHi (29003869/33554432:ℚ) (7937458216165,7937458216180) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (12939171/33554432:ℚ) (2208379300136,2208379300162) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3838045/33554432:ℚ) (321763058584,321763058595) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (21327779/33554432:ℚ) (4876100278045,4876100278071) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw469,pw470,pw471,pw472]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half true false

private def pw473 := cornerPower qLo qHi (42480007/67108864:ℚ) (4844331835973,4844331836000) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (45600377/67108864:ℚ) (5420322637567,5420322637592) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (17314183/67108864:ℚ) (1168000739817,1168000739837) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (28823161/67108864:ℚ) (2619739391857,2619739391884) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw64,pw318,![pw473,pw474,pw475,pw476]⟩

private theorem check_1100100000 : CornerCheck form profiles criticalQ box_1100100000 :=
  cornerCheck_leaf box_1100100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt83 pt117 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1100100001 : RayRectangle := box_110010000.half true true

private def pw477 := cornerPower qLo qHi (88597441/134217728:ℚ) (5177149036584,5177149036610) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (95951935/134217728:ℚ) (5874649697121,5874649697145) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (29877185/134217728:ℚ) (924398409540,924398409558) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (54008895/134217728:ℚ) (2362618761331,2362618761357) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw64,pw66,![pw477,pw478,pw479,pw480]⟩

private theorem check_1100100001 : CornerCheck form profiles criticalQ box_1100100001 :=
  cornerCheck_leaf box_1100100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_split box_110010000 true check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def box_1100100010 : RayRectangle := box_110010001.half true false

private def pw481 := cornerPower qLo qHi (89916141/134217728:ℚ) (5299813047205,5299813047231) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (86244627/134217728:ℚ) (4960938404284,4960938404310) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (31195885/134217728:ℚ) (989895469900,989895469918) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (61078803/134217728:ℚ) (2871247481388,2871247481415) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw30,pw318,![pw481,pw482,pw483,pw484]⟩

private theorem check_1100100010 : CornerCheck form profiles criticalQ box_1100100010 :=
  cornerCheck_leaf box_1100100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt122 pt118 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1100100011 : RayRectangle := box_110010001.half true true

private def pw485 := cornerPower qLo qHi (2923549/4194304:ℚ) (5643621471052,5643621471077) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (2843619/4194304:ℚ) (5401029648468,5401029648493) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (826397/4194304:ℚ) (761823992458,761823992474) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (1795043/4194304:ℚ) (2604992758879,2604992758905) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw30,pw66,![pw485,pw486,pw487,pw488]⟩

private theorem check_1100100011 : CornerCheck form profiles criticalQ box_1100100011 :=
  cornerCheck_leaf box_1100100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_split box_110010001 true check_1100100010 check_1100100011

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def box_11001001000 : RayRectangle := box_1100100100.half true false

private def pw489 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (87278741/134217728:ℚ) (5055548414685,5055548414712) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (105659243/134217728:ℚ) (6844135689803,6844135689824) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (28558485/134217728:ℚ) (860571133177,860571133194) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (46938987/134217728:ℚ) (1891556771354,1891556771378) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw15,pw489,![pw490,pw491,pw492,pw493]⟩

private def pw494 := cornerPower qLo qHi (172238755/268435456:ℚ) (4949524289585,4949524289612) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (196859997/268435456:ℚ) (6116928997767,6116928997790) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (63186851/268435456:ℚ) (1009963523754,1009963523773) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (104585309/268435456:ℚ) (2244735513118,2244735513143) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw95,pw66,![pw494,pw495,pw496,pw497]⟩

private def pw498 := cornerPower qLo qHi (179513609/268435456:ℚ) (5284935479016,5284935479042) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (206362359/268435456:ℚ) (6591471703346,6591471703368) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (53684489/268435456:ℚ) (780055295568,780055295585) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (97310455/268435456:ℚ) (2002341415627,2002341415652) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw95,pw489,![pw498,pw499,pw500,pw501]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw75.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw75 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001001000 : CornerCheck form profiles criticalQ box_11001001000 :=
  cornerCheck_leaf box_11001001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt126 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11001001001 : RayRectangle := box_1100100100.half true true

private def pw502 := cornerPower qLo qHi (186788463/268435456:ℚ) (5628394436224,5628394436249) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (215864721/268435456:ℚ) (7078973563672,7078973563691) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (44182127/268435456:ℚ) (572840966506,572840966520) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (90035601/268435456:ℚ) (1770325796021,1770325796044) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw95,pw3,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw506.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw506 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001001001 : CornerCheck form profiles criticalQ box_11001001001 :=
  cornerCheck_leaf box_11001001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt88 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1100100100 : CornerCheck form profiles criticalQ box_1100100100 :=
  cornerCheck_split box_1100100100 true check_11001001000 check_11001001001

private def box_1100100101 : RayRectangle := box_110010010.half false true

private def pw507 := cornerPower qLo qHi (95872295/134217728:ℚ) (5866923371155,5866923371179) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (105454297/134217728:ℚ) (6823106476161,6823106476182) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (20374823/134217728:ℚ) (503924856206,503924856219) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (46734041/134217728:ℚ) (1878483363665,1878483363690) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw64,pw3,![pw507,pw508,pw509,pw510]⟩

private theorem check_1100100101 : CornerCheck form profiles criticalQ box_1100100101 :=
  cornerCheck_leaf box_1100100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt129 pt123 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw511 := cornerPower qLo qHi (50414211/67108864:ℚ) (6354845582706,6354845582728) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (50249085/67108864:ℚ) (6321886885094,6321886885117) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (8471171/67108864:ℚ) (376164623978,376164623990) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (25083261/67108864:ℚ) (2101810422155,2101810422180) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw511,pw512,pw513,pw514]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt130 pt125 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw515 := cornerPower qLo qHi (51732911/67108864:ℚ) (6620315390729,6620315390750) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (40541777/67108864:ℚ) (4498709951355,4498709951383) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (9789871/67108864:ℚ) (473115007507,473115007520) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (32153169/67108864:ℚ) (3115412500784,3115412500811) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw13,pw66,![pw515,pw516,pw517,pw518]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt125 pt119 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw519 := cornerPower qLo qHi (27685169/33554432:ℚ) (7373120500498,7373120500516) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (22646479/33554432:ℚ) (5362519898630,5362519898656) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (2519345/33554432:ℚ) (165108527452,165108527460) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (14257871/33554432:ℚ) (2575591775378,2575591775404) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw519,pw520,pw521,pw522]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw523 := cornerPower qLo qHi (2040081/2097152:ℚ) (9572121230546,9572121230551) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (1105647/2097152:ℚ) (3625426953642,3625426953670) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (57071/2097152:ℚ) (33051701984,33051701989) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw523,pw524,pw525,pw524]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt133 pt121 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw526 := cornerPower qLo qHi (38916123/33554432:ℚ) (12648510100866,12648510100889) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (3026917/33554432:ℚ) (220857123474,220857123482) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (28192741/33554432:ℚ) (7588516456337,7588516456355) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw526,pw527,pw527,pw528]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt121 pt42 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw529 := cornerPower qLo qHi (21276775/16777216:ℚ) (14572893468001,14572893468041) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (3889049/16777216:ℚ) (985699611158,985699611177) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (12277657/16777216:ℚ) (6096381152342,6096381152365) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw529,pw530,pw530,pw531]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def box_111000000 : RayRectangle := box_11100000.half false false

private def pw532 := cornerPower qLo qHi (103147149/134217728:ℚ) (6588026401097,6588026401118) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (114956659/134217728:ℚ) (7822948292991,7822948293007) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (10872461/134217728:ℚ) (186226688674,186226688682) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (39459187/134217728:ℚ) (1436600665508,1436600665530) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw64,pw364,![pw532,pw533,pw534,pw535]⟩

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_leaf box_111000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt99 pt130 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw536 := cornerPower qLo qHi (27025819/33554432:ℚ) (7096748993545,7096748993564) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (27500133/33554432:ℚ) (7295168226567,7295168226585) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (1859995/33554432:ℚ) (102072721911,102072721917) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (10722917/33554432:ℚ) (1639649485857,1639649485879) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw30,pw364,![pw536,pw537,pw538,pw539]⟩

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_leaf box_111000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt137 pt131 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw540 := cornerPower qLo qHi (110422003/134217728:ℚ) (7339520243878,7339520243896) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (124459021/134217728:ℚ) (8872364551463,8872364551473) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (1370099/134217728:ℚ) (6986309774,6986309777) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (32184333/134217728:ℚ) (1040066587031,1040066587050) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw64,pw35,![pw540,pw541,pw542,pw543]⟩

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_leaf box_111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt101 pt137 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw544 := cornerPower qLo qHi (57689065/67108864:ℚ) (7868456344473,7868456344489) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (59751447/67108864:ℚ) (8318940665226,8318940665239) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (1031191/67108864:ℚ) (13358705539,13358705542) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (17808407/67108864:ℚ) (1221282753505,1221282753526) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw30,pw35,![pw544,pw545,pw546,pw547]⟩

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_leaf box_111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt139 pt138 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw548 := cornerPower qLo qHi (59007765/67108864:ℚ) (8155432565519,8155432565533) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (50044139/67108864:ℚ) (6281068264677,6281068264700) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (287509/67108864:ℚ) (1764433197,1764433201) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (24878315/67108864:ℚ) (2074656804223,2074656804248) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw13,pw364,![pw548,pw549,pw550,pw551]⟩

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_leaf box_11100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt138 pt133 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw552 := cornerPower qLo qHi (7830649/8388608:ℚ) (8966481873735,8966481873745) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (6849415/8388608:ℚ) (7252129924017,7252129924036) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (557959/8388608:ℚ) (136257455092,136257455099) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2655111/8388608:ℚ) (1614883859748,1614883859771) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw13,pw35,![pw552,pw553,pw554,pw555]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def box_111001000 : RayRectangle := box_11100100.half true false

private def pw556 := cornerPower qLo qHi (117696857/134217728:ℚ) (8120556391103,8120556391118) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (133961383/134217728:ℚ) (9969745413339,9969745413342) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (8132263/134217728:ℚ) (117530907104,117530907111) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (24909479/134217728:ℚ) (692925789043,692925789059) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw64,pw404,![pw556,pw557,pw558,pw559]⟩

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_leaf box_111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt105 pt139 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half true true

private def pw560 := cornerPower qLo qHi (124971711/134217728:ℚ) (8930362078386,8930362078396) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (143463745/134217728:ℚ) (11113646527790,11113646527801) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (17634625/134217728:ℚ) (400815826629,400815826640) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw64,pw0,![pw560,pw561,pw562,pw562]⟩

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_leaf box_111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt106 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 true check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half false true

private def pw563 := cornerPower qLo qHi (64963919/67108864:ℚ) (9498168512078,9498168512085) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (69253809/67108864:ℚ) (10511303479067,10511303479073) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (10533553/67108864:ℚ) (531331089317,531331089331) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw563,pw564,pw565,pw565]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt144 pt140 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw566 := cornerPower qLo qHi (34960023/33554432:ℚ) (10672026951494,10672026951501) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (32148841/33554432:ℚ) (9344243607861,9344243607868) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (6983017/33554432:ℚ) (830845549275,830845549292) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw566,pw567,pw568,pw568]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt145 pt142 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw569 := cornerPower qLo qHi (36278723/33554432:ℚ) (11317058405938,11317058405950) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (22441533/33554432:ℚ) (5285805980982,5285805981007) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (5664317/33554432:ℚ) (596285517243,596285517258) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (14052925/33554432:ℚ) (2517160224395,2517160224421) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw569,pw570,pw571,pw572]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt142 pt134 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw573 := cornerPower qLo qHi (67601319/67108864:ℚ) (10116556320455,10116556320459) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (49839193/67108864:ℚ) (6240347312494,6240347312517) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (7896153/67108864:ℚ) (336505667910,336505667921) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (24673369/67108864:ℚ) (2047633722710,2047633722734) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw66,pw35,![pw573,pw574,pw575,pw576]⟩

private def pw577 := cornerPower qLo qHi (74876173/67108864:ℚ) (11895611250640,11895611250657) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (59341555/67108864:ℚ) (8228672429196,8228672429209) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (17398515/67108864:ℚ) (1177030377816,1177030377836) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw577,pw578,pw579,pw579]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt146 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw580 := cornerPower qLo qHi (19958075/16777216:ℚ) (13167526416239,13167526416266) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (13596357/16777216:ℚ) (7166335645236,7166335645255) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (5207749/16777216:ℚ) (1565771332084,1565771332107) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw580,pw581,pw582,pw582]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt149 pt147 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw583 := cornerPower qLo qHi (37597423/33554432:ℚ) (11975954120461,11975954120479) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (12734225/33554432:ℚ) (2153196392159,2153196392185) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (4345617/33554432:ℚ) (391770069564,391770069576) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (21122833/33554432:ℚ) (4802044069229,4802044069256) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (20617425/16777216:ℚ) (13863636707871,13863636707905) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (8742703/16777216:ℚ) (3559082493789,3559082493817) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (4548399/16777216:ℚ) (1263415009658,1263415009678) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw587,pw588,pw589,pw588]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_leaf box_111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt147 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw590 := cornerPower qLo qHi (46190977/33554432:ℚ) (16596033263190,16596033263250) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (12529279/33554432:ℚ) (2098530578806,2098530578831) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (20917887/33554432:ℚ) (4728406991354,4728406991381) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw590,pw591,pw591,pw592]⟩

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_leaf box_111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt152 pt136 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw593 := cornerPower qLo qHi (44872277/33554432:ℚ) (15851376793101,15851376793153) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (22236587/33554432:ℚ) (5209500790834,5209500790860) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (13847979/33554432:ℚ) (2459225046052,2459225046079) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw593,pw594,pw595,pw595]⟩

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_leaf box_111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt150 pt152 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw596 := cornerPower qLo qHi (12457101/8388608:ℚ) (18714619029433,18714619029515) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (4320115/8388608:ℚ) (3493191364962,3493191364990) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw596,pw597,pw597,pw597]⟩

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_leaf box_111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt154 pt153 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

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
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox11Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)], ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)], ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)], ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)], ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)], ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)], ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)], ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaCompactBox11Chart1.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox11Chart1.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

