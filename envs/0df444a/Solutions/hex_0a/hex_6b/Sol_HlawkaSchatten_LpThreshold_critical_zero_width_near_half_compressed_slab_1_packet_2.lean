-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:12:27.784738+00:00
-- url     : https://prove2.me/submissions/6d7eff8e-7ea5-4e9c-91c9-327a116af0ca

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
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
set_option maxRecDepth 16000
set_option maxHeartbeats 65000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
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


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def lowerLogSumFrom (b : ℕ) (a j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*a/(2*j+1)+lowerLogSumFrom b (a*b/logScale) (j+1) n

def upperLogSumFrom (b : ℕ) (a j : ℕ) : ℕ → ℕ
  | 0 => ceilDiv (9*a) 4
  | n+1 => ceilDiv (2*a) (2*j+1)+upperLogSumFrom b (ceilDiv (a*b) logScale) (j+1) n

private theorem lowerLogSumFrom_eq (a b : ℕ) (n j : ℕ) :
    lowerLogSumFrom b (lowerLogPower a b j) j n =
      ∑ k ∈ Finset.range n, 2*lowerLogPower a b (j+k)/(2*(j+k)+1) := by
  induction n generalizing j with
  | zero => simp [lowerLogSumFrom]
  | succ n ih =>
    rw [Finset.sum_range_succ',lowerLogSumFrom,
      show lowerLogPower a b j*b/logScale=lowerLogPower a b (j+1) from rfl,ih]
    simp only [add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show j+1+k=j+(k+1) by omega]

private theorem upperLogSumFrom_eq (a b : ℕ) (n j : ℕ) :
    upperLogSumFrom b (upperLogPower a b j) j n =
      (∑ k ∈ Finset.range n, ceilDiv (2*upperLogPower a b (j+k)) (2*(j+k)+1))+
        ceilDiv (9*upperLogPower a b (j+n)) 4 := by
  induction n generalizing j with
  | zero => simp [upperLogSumFrom]
  | succ n ih =>
    rw [Finset.sum_range_succ',upperLogSumFrom,
      show ceilDiv (upperLogPower a b j*b) logScale=upperLogPower a b (j+1) from rfl,ih]
    simp only [add_zero]
    rw [show j+1+n=j+(n+1) by omega,←add_assoc,add_comm (ceilDiv _ _)]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show j+1+k=j+(k+1) by omega]

def normalizedLogBoundsLinear (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (lowerLogSumFrom loSq lo 0 n, upperLogSumFrom hiSq hi 0 n)

theorem normalizedLogBoundsLinear_eq (n a b : ℕ) :
    normalizedLogBoundsLinear n a b=normalizedLogBoundsWithTerms n a b := by
  unfold normalizedLogBoundsLinear normalizedLogBoundsWithTerms
  apply Prod.ext
  · simpa only [Nat.zero_add,lowerLogPower] using lowerLogSumFrom_eq _ _ n 0
  · simpa only [Nat.zero_add,upperLogPower,ceilDiv] using upperLogSumFrom_eq _ _ n 0


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsLinear 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 := by
  unfold normalizedLogBounds
  rw [normalizedLogBoundsLinear_eq]
  exact normalizedLogBoundsWithTerms_sound 22 a b hb hba hab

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
open Set
theorem rayPoint_mem_same_interval {a b x y : ℝ} {main : Fin 3}
    (hA : a≤1) (hB : 1≤b) (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b) (i : Fin 3) :
    a≤rayPoint main x y i ∧ rayPoint main x y i≤b := by
  fin_cases main <;> fin_cases i <;> first
    | exact ⟨hA,hB⟩
    | exact hx
    | exact hy

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
local notation "qC" => criticalQ
theorem criticalQ_between_one_two : 1<qC ∧ qC<2 := by
  obtain ⟨ha,hb⟩ := criticalQ_rational_bounds
  constructor
  · exact (by norm_num : (1:ℝ)<((39624/25000:ℚ):ℝ)).trans_le ha
  · exact hb.trans_lt (by norm_num)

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_abs_sub_bound {q x y : ℝ} (hq : 1<q) (h₂ : q≤2) :
    |signedMoment q y-signedMoment q x|≤2^(2-q)*|y-x|^(q-1) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h

private theorem multiply_power_sub_one {x q : ℝ} (_hx : 0≤x) (hq : 0<q) :
    x*x^(q-1)=x^q := by
  by_cases h0 : x=0
  · simp [h0,Real.zero_rpow hq.ne']
  · rw [mul_comm,← Real.rpow_add_one h0]
    congr 1
    ring

theorem moment_taylor_upper {q : ℝ} (hq : 1<q) (h₂ : q≤2) (x d : ℝ) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+2^(2-q)*moment q d := by
  let C := 2^(2-q)*moment q d
  let f := fun t : ℝ => (moment q x+q*signedMoment q x*d*t+C*t^q)-moment q (x+d*t)
  have hder (t : ℝ) :
      HasDerivAt f (C*q*t^(q-1)-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have hA := ((hasDerivAt_id t).const_mul (q*signedMoment q x*d)).const_add (moment q x)
    have hB := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hD : HasDerivAt (fun s : ℝ => x+d*s) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have hE := (hasDerivAt_moment hq _).comp t hD
    convert (hA.add hB).sub hE using 1 <;> first | rfl | ring
  have hf : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht₀ := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have hq₀ : 0<q := zero_lt_one.trans hq
    let g := signedMoment q (x+d*t)-signedMoment q x
    have H : |g|≤2^(2-q)*(|d|^(q-1)*t^(q-1)) := by
      have H := signedMoment_abs_sub_bound (x:=x) (y:=x+d*t) hq h₂
      simpa only [g,add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀,
        Real.mul_rpow (abs_nonneg d) ht₀] using H
    have HH : q*d*g≤C*q*t^(q-1) := by
      calc
        q*d*g = q*(d*g) := by ring
        _ ≤ q*(|d| * |g|) := mul_le_mul_of_nonneg_left
          (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (2^(2-q)*(|d|^(q-1)*t^(q-1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = C*q*t^(q-1) := by
          dsimp [C,moment]
          calc
            _ = ((2:ℝ)^(2-q))*(|d| * |d|^(q-1))*q*t^(q-1) := by ring
            _ = _ := by rw [multiply_power_sub_one (abs_nonneg d) hq₀]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr HH
  have H := hf (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  simpa only [f,Real.zero_rpow (by linarith only [hq] : q≠0),mul_zero,add_zero,sub_self,
    Real.one_rpow,mul_one,sub_nonneg] using H

/-- A weighted collection of translated moments gains a power of its center gradient. -/
theorem weighted_moment_descent {ι : Type*} [Fintype ι] {q A : ℝ}
    (hq : 1<q) (h₂ : q≤2) (hA : 2^(2-q)≤A)
    (w x u : ι → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hu : ∀ i,|u i|=1) :
    let g := ∑ i,w i*u i*signedMoment q (x i)
    ∃ s : ℝ, (∑ i,w i*moment q (x i+u i*s))≤
      (∑ i,w i*moment q (x i))-(q-1)*(|g|^(q/(q-1))/A^(1/(q-1))) := by
  intro g
  let R : ℝ := 1/(q-1)
  let b := (|g|/A)^R
  let s := if 0≤g then -b else b
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hR : R*(q-1)=1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hb : 0≤b := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA₀.le) _
  have hB : b^(q-1)=|g|/A := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hA₀.le),hR,Real.rpow_one]
  have hp : 0<q := zero_lt_one.trans hq
  have hP : A*b^q=|g| * b := by
    rw [← multiply_power_sub_one hb hp,hB]
    field_simp [hA₀.ne']
  have hS : |s|=b := by
    dsimp only [s]
    split <;> simp [abs_of_nonneg hb]
  have hGs : g*s= -(|g| * b) := by
    dsimp only [s]
    split
    · rw [abs_of_nonneg ‹0≤g›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹¬0≤g›)]; ring
  have hExp : R+1=q/(q-1) := by
    dsimp [R]
    field_simp [sub_ne_zero.mpr hq.ne']
    <;> ring
  have hGain : |g| * b=|g|^(q/(q-1))/A^R := by
    dsimp only [b]
    rw [Real.div_rpow (abs_nonneg _) hA₀.le,←mul_div_assoc,←hExp,mul_comm |g|]
    by_cases hg : g=0
    · have hr : 0<R+1 := by dsimp [R]; positivity
      simp [hg,Real.zero_rpow hr.ne']
    · rw [Real.rpow_add_one (abs_ne_zero.mpr hg)]
  refine ⟨s,?_⟩
  have upper (i : ι) :
      moment q (x i+u i*s)≤moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q := by
    have H := moment_taylor_upper hq h₂ (x i) (u i*s)
    have hpw : moment q (u i*s)=b^q := by rw [moment,abs_mul,hu i,one_mul,hS]
    rw [hpw] at H
    have hPow := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hb q)
    linarith only [H,hPow,show q * signedMoment q (x i) * (u i*s)=q*s*(u i*signedMoment q (x i)) by ring]
  calc
    _ ≤ ∑ i,w i*(moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw i)
    _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      have h (i : ι) : w i*(q*s*(u i*signedMoment q (x i)))=q*s*(w i*u i*signedMoment q (x i)) := by ring
      simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      change _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q
      ring
    _ = _ := by
      rw [hGs,hP,← hGain]
      ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem hasDerivAt_signedMoment_away (q : ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (signedMoment q) ((q-1)*|x|^(q-2)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := ((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_id x).neg).neg
    simp only [Function.comp_apply,id_eq,neg_mul,one_mul,mul_neg,mul_one,neg_neg,
      show q-1-1=q-2 by ring] at H
    rw [abs_of_neg h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)
  · have H := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx)
    rw [show q-1-1=q-2 by ring] at H
    rw [abs_of_pos h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_pos (show (0:ℝ)≤y from hy.le)

noncomputable def momentRayValue {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*moment q (x i+t*y i)

noncomputable def momentRaySlope {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*(q*signedMoment q (x i+t*y i)*y i)

noncomputable def momentRayCurvature {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*|x i+t*y i|^(q-2)*(y i)^2

theorem hasDerivAt_momentRayValue {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w x y : ι → ℝ) (t : ℝ) :
    HasDerivAt (momentRayValue q w x y) (momentRaySlope q w x y t) t := by
  apply HasDerivAt.fun_sum (u:=Finset.univ)
  intro i _
  have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
  exact ((hasDerivAt_moment hq _).comp t ha).const_mul (w i)

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring

end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
noncomputable def seamWeights (ε τ d : ℝ) : Fin 4 → ℝ :=
  ![1/2-d,(1/2+d-ε)*(1-τ),(1/2+d-ε)*τ,ε]

noncomputable def seamCoefficients (D ε τ d : ℝ) : Fin 3 → ℝ :=
  let w := seamWeights ε τ d
  ![w 2+ε-ε*(D*d)*τ,w 1+ε-ε*(D*d)*(1-τ),w 0-ε+ε*(D*d)]

def seamArguments (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x 2,-x 1,-x 0,x 2-x 0-x 1]

noncomputable def seamGrad (q : ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i,w i*signedMoment q (seamArguments x i)

noncomputable def seamDefect (q D τ d : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  moment q (x 2-x 0-x 1)+moment q (x 2)-moment q (x 0)-moment q (x 1)-
    D*d*(moment q (x 2)-τ*moment q (x 0)-(1-τ)*moment q (x 1))

noncomputable def shiftedMoment (q : ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i,w i*moment q (seamArguments x i-s)

theorem seamWeights_sum (ε τ d : ℝ) : (∑ i,seamWeights ε τ d i)=1 := by
  rw [Fin.sum_univ_four]
  change 1/2-d+(1/2+d-ε)*(1-τ)+(1/2+d-ε)*τ+ε=1
  ring

theorem seamWeights_nonneg {ε τ d : ℝ} (hε : 0≤ε) (hε₁ : ε≤1/8)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hd : 0≤d) (hd₁ : d≤1/8) :
    ∀ i,0≤seamWeights ε τ d i := by
  have hm : 0≤1/2+d-ε := by linarith only [hd,hε₁]
  intro i
  fin_cases i
  · change 0≤1/2-d
    linarith only [hd₁]
  · exact mul_nonneg hm (sub_nonneg.mpr hτ₁)
  · exact mul_nonneg hm hτ
  · exact hε

theorem seamCoefficients_sum (D ε τ d : ℝ) : (∑ i,seamCoefficients D ε τ d i)=1 := by
  rw [Fin.sum_univ_three]
  change (1/2+d-ε)*τ+ε-ε*(D*d)*τ+
    ((1/2+d-ε)*(1-τ)+ε-ε*(D*d)*(1-τ))+(1/2-d-ε+ε*(D*d))=1
  ring

theorem seamCoefficients_nonneg {D ε τ d : ℝ} (hD : 0≤D) (hε : 0≤ε) (hε₁ : ε≤1/8)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hd : 0≤d) (hd₁ : d≤1/8) (hc : D*d≤1) :
    ∀ i,0≤seamCoefficients D ε τ d i := by
  have hw := seamWeights_nonneg hε hε₁ hτ hτ₁ hd hd₁
  have hκ : 0≤D*d := mul_nonneg hD hd
  have h0 : ε*(D*d)≤ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hε
  have h1 : ε*(D*d)*τ≤ε := mul_le_of_le_one_right (mul_nonneg hε hκ) hτ₁ |>.trans h0
  have h2 : ε*(D*d)*(1-τ)≤ε := mul_le_of_le_one_right (mul_nonneg hε hκ) (by linarith only [hτ]) |>.trans h0
  have h3 : 0≤ε*(D*d) := mul_nonneg hε hκ
  intro i
  fin_cases i
  · change 0≤seamWeights ε τ d 2+ε-ε*(D*d)*τ
    linarith only [hw 2,h1]
  · change 0≤seamWeights ε τ d 1+ε-ε*(D*d)*(1-τ)
    linarith only [hw 1,h2]
  · change 0≤1/2-d-ε+ε*(D*d)
    linarith only [hd₁,hε₁,h3]

theorem seam_shiftedMoment_identity {q : ℝ} (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (s : ℝ) :
    (∑ i,w i*moment q ((signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2+2*s))/2)) =
      shiftedMoment q w x s := by
  have he (i : Fin 4) :
      (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2+2*s))/2=seamArguments x i-s := by
    fin_cases i
    · change (x 0+x 1+x 2-(x 0+x 1-x 2+2*s))/2=x 2-s
      ring
    · change (x 0-x 1-x 2-(x 0+x 1-x 2+2*s))/2= -x 1-s
      ring
    · change (-x 0+x 1-x 2-(x 0+x 1-x 2+2*s))/2= -x 0-s
      ring
    · change (-x 0-x 1+x 2-(x 0+x 1-x 2+2*s))/2=x 2-x 0-x 1-s
      ring
  simp_rw [he,shiftedMoment]

theorem seam_unshifted_defect (q D ε τ d : ℝ) (x : Fin 3 → ℝ) :
    shiftedMoment q (seamWeights ε τ d) x 0 -
      (∑ i,seamCoefficients D ε τ d i*moment q (x i))=ε*seamDefect q D τ d x := by
  rw [shiftedMoment,Fin.sum_univ_four,Fin.sum_univ_three]
  simp only [sub_zero]
  change (1/2-d)*moment q (x 2)+(1/2+d-ε)*(1-τ)*moment q (-x 1)+
    (1/2+d-ε)*τ*moment q (-x 0)+ε*moment q (x 2-x 0-x 1)-
    (((1/2+d-ε)*τ+ε-ε*(D*d)*τ)*moment q (x 0)+
    ((1/2+d-ε)*(1-τ)+ε-ε*(D*d)*(1-τ))*moment q (x 1)+
    (1/2-d-ε+ε*(D*d))*moment q (x 2))=_
  simp only [moment_even,seamDefect]
  ring

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem seam_budget_of_shift {q D ε τ d : ℝ} {x : Fin 3 → ℝ} {s : ℝ}
    (h : shiftedMoment q (seamWeights ε τ d) x s≤
      ∑ i,seamCoefficients D ε τ d i*moment q (x i)) :
    RayBudget q (seamWeights ε τ d) (seamCoefficients D ε τ d) x (x 0+x 1-x 2+2*s) := by
  unfold RayBudget
  rw [seam_shiftedMoment_identity]
  exact h

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def seamLinearScore (D e τ d : ℝ) (u : Fin 4 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i,seamWeights e τ d i*u i) + (∑ j,seamCoefficients D e τ d j*v j)

private theorem seam_blend_linear_le {θ cap : ℝ} {u w w₀ w₁ : Fin 4 → ℝ} {v a a₀ a₁ : Fin 3 → ℝ}
    (hθ : 0≤θ) (hθ₁ : θ≤1) (W : ∀ i, w i=θ*w₀ i+(1-θ)*w₁ i)
    (A : ∀ j, a j=θ*a₀ j+(1-θ)*a₁ j)
    (b₀ : (∑ i,w₀ i*u i)+(∑ j,a₀ j*v j)≤cap)
    (b₁ : (∑ i,w₁ i*u i)+(∑ j,a₁ j*v j)≤cap) : (∑ i,w i*u i)+(∑ j,a j*v j)≤cap := by
  have H := add_le_add (mul_le_mul_of_nonneg_left b₀ hθ) (mul_le_mul_of_nonneg_left b₁ (sub_nonneg.mpr hθ₁))
  simp only [W,A,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  nlinarith only [H]

theorem seam_parameter_endpoint_linear_upper {D e τ d e₀ e₁ t₀ t₁ d₀ d₁ cap : ℝ}
    (u : Fin 4 → ℝ) (v : Fin 3 → ℝ)
    (he₀ : e₀≤e) (he₁ : e≤e₁) (ht₀ : t₀≤τ) (ht₁ : τ≤t₁) (hd₀ : d₀≤d) (hd₁ : d≤d₁)
    (corners : ∀ i j k : Fin 2, seamLinearScore D (![e₀,e₁] i) (![t₀,t₁] j) (![d₀,d₁] k) u v≤cap) :
    seamLinearScore D e τ d u v≤cap := by
  obtain ⟨a,ha,ha',haE⟩ := exists_blend he₀ he₁
  obtain ⟨b,hb,hb',hbT⟩ := exists_blend ht₀ ht₁
  obtain ⟨c,hc,hc',hcD⟩ := exists_blend hd₀ hd₁
  have mixE (j k : Fin 2) : seamLinearScore D e (![t₀,t₁] j) (![d₀,d₁] k) u v≤cap := by
    refine seam_blend_linear_le ha ha' ?_ ?_ (corners 0 j k) (corners 1 j k)
    · intro i
      fin_cases i <;> simp [seamWeights,Matrix.cons_val_two,Matrix.cons_val_three,haE] <;> ring
    · intro i
      fin_cases i <;> simp [seamWeights,seamCoefficients,Matrix.cons_val_two,Matrix.cons_val_three,haE] <;> ring
  have mixT (k : Fin 2) : seamLinearScore D e τ (![d₀,d₁] k) u v≤cap := by
    refine seam_blend_linear_le hb hb' ?_ ?_ (mixE 0 k) (mixE 1 k)
    · intro i
      fin_cases i <;> simp [seamWeights,Matrix.cons_val_two,Matrix.cons_val_three,hbT] <;> ring
    · intro i
      fin_cases i <;> simp [seamWeights,seamCoefficients,Matrix.cons_val_two,Matrix.cons_val_three,hbT] <;> ring
  refine seam_blend_linear_le hc hc' ?_ ?_ (mixT 0) (mixT 1)
  · intro i
    fin_cases i <;> simp [seamWeights,Matrix.cons_val_two,Matrix.cons_val_three,hcD] <;> ring
  · intro i
    fin_cases i <;> simp [seamWeights,seamCoefficients,Matrix.cons_val_two,Matrix.cons_val_three,hcD] <;> ring

theorem seam_parameter_endpoint_mix {q D e τ d e₀ e₁ t₀ t₁ d₀ d₁ h : ℝ} (x : Fin 3 → ℝ)
    (he₀ : e₀≤e) (he₁ : e≤e₁) (ht₀ : t₀≤τ) (ht₁ : τ≤t₁) (hd₀ : d₀≤d) (hd₁ : d≤d₁)
    (corners : ∀ i j k : Fin 2,
      RayBudget q (seamWeights (![e₀,e₁] i) (![t₀,t₁] j) (![d₀,d₁] k))
        (seamCoefficients D (![e₀,e₁] i) (![t₀,t₁] j) (![d₀,d₁] k)) x h) :
    RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  let U (i : Fin 4) := moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)
  let V (j : Fin 3) := -(moment q (x j))
  have H := seam_parameter_endpoint_linear_upper (cap:=0) U V he₀ he₁ ht₀ ht₁ hd₀ hd₁ (D:=D)
    (fun i j k => by
      simpa only [seamLinearScore,RayBudget,U,V,mul_neg,Finset.sum_neg_distrib,←sub_eq_add_neg,sub_nonpos] using corners i j k)
  simpa only [seamLinearScore,RayBudget,U,V,mul_neg,Finset.sum_neg_distrib,←sub_eq_add_neg,sub_nonpos] using H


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

def rayLeafFromScaled (trial : RayTrial) (data : Fin (4+3) → PackedPowerRow)
    (r : RayRectangle) (main : Fin 3) : RayLeaf :=
  ⟨trial,fun i =>
    let center := trial.midpoints r main i
    let rx := (r.horizontal.hi-r.horizontal.lo)/2
    let ry := (r.vertical.hi-r.vertical.lo)/2
    let range := affineArgumentInterval center (trial.first main i) (trial.second main i) rx ry
    ⟨powerIntervalFromScaled |center| (data i).center,
      powerIntervalFromScaled |range.lo| (data i).left,
      powerIntervalFromScaled |range.hi| (data i).right⟩⟩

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

set_option autoImplicit false
set_option maxHeartbeats 4500000

abbrev SeamParameterBox := Fin 3 → RatInterval

def SeamParameterBox.Contains (b : SeamParameterBox) (v : Fin 3 → ℝ) : Prop :=
  ∀ i,(b i).Contains (v i)

def SeamParameterBox.half (b : SeamParameterBox) (i : Fin 3) (right : Bool) : SeamParameterBox :=
  let z := ((b i).lo+(b i).hi)/2
  Function.update b i (if right then ⟨z,(b i).hi⟩ else ⟨(b i).lo,z⟩)

theorem SeamParameterBox.half_covers {b : SeamParameterBox} {v : Fin 3 → ℝ}
    (hv : b.Contains v) (i : Fin 3) : ∃ side, (b.half i side).Contains v := by
  let z : ℚ := ((b i).lo+(b i).hi)/2
  rcases le_total (v i) (z:ℝ) with h | h
  · refine ⟨false,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [SeamParameterBox.half,RatInterval.Contains,z] using
        (show ((b i).lo:ℝ)≤v i ∧ v i≤(z:ℝ) from ⟨(hv i).1,h⟩)
    · simpa [SeamParameterBox.half,Function.update_of_ne he] using hv j
  · refine ⟨true,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [SeamParameterBox.half,RatInterval.Contains,z] using
        (show (z:ℝ)≤v i ∧ v i≤((b i).hi:ℝ) from ⟨h,(hv i).2⟩)
    · simpa [SeamParameterBox.half,Function.update_of_ne he] using hv j

def seamParameterEndpoint (p : SeamParameterBox) (coordinate : Fin 3) (endPoint : Fin 2) : ℚ :=
  ![(p coordinate).lo,(p coordinate).hi] endPoint

def seamRawWeights (D t d : ℚ) : Fin 4 → ℚ :=
  ![D*d*t-1,D*d*(1-t)-1,1-D*d,1]

def seamGradientWeights (e t d : ℚ) : Fin 4 → ℚ :=
  ![-(1/2+d-e)*t,-(1/2+d-e)*(1-t),1/2-d,e]

def seamCellRange (r : RayRectangle) (main : Fin 3) (i : Fin 4) : RatInterval :=
  affineArgumentInterval (omittedCornerCenter r main i) (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius

def seamCellRawUpper (r : RayRectangle) (main : Fin 3) (data : Fin 4 → PackedPowerRow)
    (qUpper D t d : ℚ) : ℚ :=
  let powers := omittedCornerPowerRows r main data
  affinePowerBound (seamRawWeights D t d) (omittedCornerX main) (omittedCornerY main)
    (fun i => (powers i).center.values) (fun i => (powers i).slopes (seamCellRange r main i))
    r.horizontal.radius r.vertical.radius qUpper

def seamCellGradientRange (r : RayRectangle) (main : Fin 3) (data : Fin 4 → PackedPowerRow)
    (e t d : ℚ) : RatInterval :=
  RatInterval.sum fun i =>
    ((omittedCornerPowerRows r main data i).slopes (seamCellRange r main i)).scale
      (seamGradientWeights e t d i)

def RatInterval.absLower (I : RatInterval) : ℚ := max 0 (max I.lo (-I.hi))

theorem RatInterval.abs_lower_le {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    (I.absLower:ℝ)≤|x| := by
  simp only [RatInterval.absLower,Rat.cast_max,Rat.cast_zero,Rat.cast_neg,max_le_iff]
  exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩

structure SeamGradientCell where
  rawUpper : ℚ
  gradientRange : RatInterval
  separation : ℚ
  powers : Fin 4 → PackedPowerRow

def SeamGradientCell.Valid (s : SeamGradientCell) (p : SeamParameterBox) (r : RayRectangle)
    (main : Fin 3) (D lo hi : ℚ) : Prop :=
  (∀ i, (omittedCornerPowerRows r main s.powers i).Valid (omittedCornerCenter r main i)
    (seamCellRange r main i) lo hi) ∧
  (∀ i : Fin 4, s.separation≤(seamCellRange r main i).absLower) ∧
  (∀ j k : Fin 2, seamCellRawUpper r main s.powers hi D
    (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k) ≤ s.rawUpper) ∧
  ∀ i j k : Fin 2,
    let range := seamCellGradientRange r main s.powers
      (seamParameterEndpoint p 2 i) (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)
    s.gradientRange.lo≤range.lo ∧ range.hi≤s.gradientRange.hi

instance (s : SeamGradientCell) (p : SeamParameterBox) (r : RayRectangle) (main : Fin 3) (D lo hi : ℚ) :
    Decidable (s.Valid p r main D lo hi) := by
  unfold SeamGradientCell.Valid
  infer_instance

private theorem seam_omitted_gradient_odd (q : ℝ) (hq : 1<q) (x : ℝ) :
    signedMoment q (-x) = -signedMoment q x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [signedMoment,not_le.mpr h,neg_nonneg.mpr h.le]
  · simp [signedMoment,Real.zero_rpow (sub_pos.mpr hq).ne']
  · simp [signedMoment,h.le,not_le.mpr (neg_lt_zero.mpr h)]

private theorem seam_raw_as_rows (q : ℝ) (D t d : ℚ) (x : Fin 3 → ℝ) :
    seamDefect q D t d x = ∑ i,(seamRawWeights D t d i:ℝ)*moment q (omittedCornerArgs x i) := by
  rw [Fin.sum_univ_four]
  simp [seamRawWeights,seamDefect,omittedCornerArgs,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

private theorem seam_gradient_as_rows {q : ℝ} (hq : 1<q) (e t d : ℚ) (x : Fin 3 → ℝ) :
    seamGrad q (seamWeights e t d) x =
      ∑ i,(seamGradientWeights e t d i:ℝ)*signedMoment q (omittedCornerArgs x i) := by
  rw [seamGrad,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [seamGradientWeights,seamWeights,seamArguments,omittedCornerArgs,Matrix.cons_val_two,
    Matrix.cons_val_three,seam_omitted_gradient_odd q hq]
  ring

private theorem seam_raw_linear (q D t d : ℝ) (x : Fin 3 → ℝ) :
    seamLinearScore D 1 t d (fun i => moment q (seamArguments x i)) (fun j => -moment q (x j)) =
      seamDefect q D t d x := by
  simpa only [seamLinearScore,shiftedMoment,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,
    neg_zero,add_zero,one_mul] using seam_unshifted_defect q D 1 t d x

private theorem seam_gradient_linear (q e t d z : ℝ) (x : Fin 3 → ℝ) :
    seamLinearScore 0 e t d (fun i => z*signedMoment q (seamArguments x i)) (fun _ => 0) =
      z*seamGrad q (seamWeights e t d) x := by
  simp only [seamLinearScore,seamGrad,mul_zero,Finset.sum_const_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem SeamGradientCell.bounds {q : ℝ} {lo hi D : ℚ} {p : SeamParameterBox} {r : RayRectangle}
    {main : Fin 3} {s : SeamGradientCell} {e t d x y : ℝ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (valid : s.Valid p r main D lo hi)
    (hp : p.Contains ![t,d,e]) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    seamDefect q D t d (rayPoint main x y)≤(s.rawUpper:ℝ) ∧
      s.gradientRange.Contains (seamGrad q (seamWeights e t d) (rayPoint main x y)) ∧
      ∀ i, (s.separation:ℝ)≤|seamArguments (rayPoint main x y) i| := by
  let R := rayPoint main x y
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have H (i : Fin 4) := PowerRowCertificate.sound (valid.1 i) hlo hl hh
  have hrange (i : Fin 4) : (seamCellRange r main i).Contains (omittedCornerArgs R i) := by
    rw [show omittedCornerArgs R i=omittedCornerArgs (rayPoint main x y) i from rfl,omittedCornerArgs_affine]
    exact affineArgument_contains (omittedCorner_centered hx) (omittedCorner_centered hy)
  have hRaw (u v : ℚ) :
      seamDefect q D u v R≤(seamCellRawUpper r main s.powers hi D u v:ℝ) := by
    rw [seam_raw_as_rows]
    have upper := affinePowerBound_sound hq (seamRawWeights D u v) (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (fun i => (omittedCornerPowerRows r main s.powers i).center.values)
      (fun i => (omittedCornerPowerRows r main s.powers i).slopes (seamCellRange r main i))
      hh (fun i => (H i).1) (fun i => (H i).2) (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at upper
    simp_rw [← omittedCornerArgs_affine] at upper
    exact upper
  have hGrad (a u v : ℚ) :
      (seamCellGradientRange r main s.powers a u v).Contains (seamGrad q (seamWeights a u v) R) := by
    rw [seam_gradient_as_rows hq]
    exact RatInterval.contains_sum fun i =>
      RatInterval.contains_scale ((H i).2 _ (hrange i)) (seamGradientWeights a u v i)
  have ht : (p 0).Contains t := hp 0
  have hd : (p 1).Contains d := hp 1
  have he : (p 2).Contains e := hp 2
  have castEndpoint (i : Fin 3) (j : Fin 2) :
      (seamParameterEndpoint p i j:ℝ) = ![((p i).lo:ℝ),((p i).hi:ℝ)] j := by
    fin_cases j <;> rfl
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [← seam_raw_linear]
    apply seam_parameter_endpoint_linear_upper _ _ (le_refl (1:ℝ)) (le_refl (1:ℝ))
      ht.1 ht.2 hd.1 hd.2
    intro i j k
    rw [show (![1,1] i:ℝ)=1 by fin_cases i <;> rfl,←castEndpoint,←castEndpoint,seam_raw_linear]
    exact (hRaw _ _).trans (by exact_mod_cast valid.2.2.1 j k)
  · have lower := seam_parameter_endpoint_linear_upper (D:=0) (cap:=-(s.gradientRange.lo:ℝ))
      (fun i => (-1:ℝ)*signedMoment q (seamArguments R i)) (fun _ => 0) he.1 he.2 ht.1 ht.2 hd.1 hd.2
      (fun i j k => by
        rw [←castEndpoint,←castEndpoint,←castEndpoint,seam_gradient_linear,neg_one_mul,neg_le_neg_iff]
        exact (show (s.gradientRange.lo:ℝ)≤(seamCellGradientRange r main s.powers
          (seamParameterEndpoint p 2 i) (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)).lo by
            exact_mod_cast (valid.2.2.2 i j k).1).trans (hGrad _ _ _).1)
    rw [seam_gradient_linear,neg_one_mul,neg_le_neg_iff] at lower
    exact lower
  · have upper := seam_parameter_endpoint_linear_upper (D:=0) (cap:=(s.gradientRange.hi:ℝ))
      (fun i => (1:ℝ)*signedMoment q (seamArguments R i)) (fun _ => 0) he.1 he.2 ht.1 ht.2 hd.1 hd.2
      (fun i j k => by
        rw [←castEndpoint,←castEndpoint,←castEndpoint,seam_gradient_linear,one_mul]
        exact (hGrad _ _ _).2.trans (by exact_mod_cast (valid.2.2.2 i j k).2))
    rw [seam_gradient_linear,one_mul] at upper
    exact upper
  · intro i
    have h (j : Fin 4) : (s.separation:ℝ)≤|omittedCornerArgs R j| :=
      (show (s.separation:ℝ)≤(seamCellRange r main j).absLower by exact_mod_cast valid.2.1 j).trans
        (RatInterval.abs_lower_le (hrange j))
    fin_cases i
    · exact h 2
    · change (s.separation:ℝ)≤|-R 1|
      rw [abs_neg]
      exact h 1
    · change (s.separation:ℝ)≤|-R 0|
      rw [abs_neg]
      exact h 0
    · exact h 3


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def seamCornerRayProfile (D e t d : ℚ) : RayProfile :=
  let w : Fin 4 → ℚ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
  ⟨w,![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]⟩

def seamCornerProfiles (D : ℚ) (p : SeamParameterBox) : List RayProfile :=
  (List.finRange 2).flatMap fun i =>
    (List.finRange 2).flatMap fun j =>
      (List.finRange 2).map fun k =>
        seamCornerRayProfile D (seamParameterEndpoint p 2 i)
          (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)

private theorem seam_corner_profile_weight_cast (D e t d : ℚ) (i : Fin 4) :
    ((seamCornerRayProfile D e t d).weights i:ℝ)=seamWeights e t d i := by
  fin_cases i <;> simp [seamCornerRayProfile,seamWeights,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem seam_corner_profile_coefficient_cast (D e t d : ℚ) (i : Fin 3) :
    ((seamCornerRayProfile D e t d).coefficients i:ℝ)=seamCoefficients D e t d i := by
  fin_cases i <;> simp [seamCornerRayProfile,seamCoefficients,seamWeights,Matrix.cons_val_two,Matrix.cons_val_three]

theorem seam_corner_profiles_sound {D : ℚ} {q e t d h : ℝ} {p : SeamParameterBox}
    (x : Fin 3 → ℝ) (hp : p.Contains ![t,d,e])
    (H : (seamCornerProfiles D p).Forall fun z => RayBudget q (fun i => z.weights i)
      (fun i => z.coefficients i) x h) :
    RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  have ht : (p 0).Contains t := hp 0
  have hd : (p 1).Contains d := hp 1
  have he : (p 2).Contains e := hp 2
  apply seam_parameter_endpoint_mix x he.1 he.2 ht.1 ht.2 hd.1 hd.2
  intro i j k
  let z := seamCornerRayProfile D (seamParameterEndpoint p 2 i)
    (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)
  have hz : z∈seamCornerProfiles D p := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨j,List.mem_finRange j,?_⟩⟩
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
  have castEndpoint (a : Fin 3) (b : Fin 2) :
      (seamParameterEndpoint p a b:ℝ) = ![((p a).lo:ℝ),((p a).hi:ℝ)] b := by
    fin_cases b <;> rfl
  have I := List.forall_iff_forall_mem.mp H z hz
  simpa only [z,seam_corner_profile_weight_cast,seam_corner_profile_coefficient_cast,castEndpoint] using I

def seamCornerIndex (i j k : Fin 2) : Fin 8 :=
  ⟨4*j.val+2*k.val+i.val,by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    omega⟩

theorem seam_corner_indexed_profiles_sound {D : ℚ} {q e t d h : ℝ} {p : SeamParameterBox}
    {W : Fin 8 → Fin 4 → ℚ} {A : Fin 8 → Fin 3 → ℚ}
    (x : Fin 3 → ℝ) (hp : p.Contains ![t,d,e])
    (weights : ∀ i j k : Fin 2, W (seamCornerIndex i j k) =
      (seamCornerRayProfile D (seamParameterEndpoint p 2 i)
        (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)).weights)
    (coefficients : ∀ i j k : Fin 2, A (seamCornerIndex i j k) =
      (seamCornerRayProfile D (seamParameterEndpoint p 2 i)
        (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)).coefficients)
    (H : ∀ j : Fin 8, RayBudget q (fun i => W j i) (fun i => A j i) x h) :
    RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  have ht : (p 0).Contains t := hp 0
  have hd : (p 1).Contains d := hp 1
  have he : (p 2).Contains e := hp 2
  apply seam_parameter_endpoint_mix x he.1 he.2 ht.1 ht.2 hd.1 hd.2
  intro i j k
  have castEndpoint (a : Fin 3) (b : Fin 2) :
      (seamParameterEndpoint p a b:ℝ) = ![((p a).lo:ℝ),((p a).hi:ℝ)] b := by
    fin_cases b <;> rfl
  have I := H (seamCornerIndex i j k)
  simpa only [weights i j k,coefficients i j k,seam_corner_profile_weight_cast,
    seam_corner_profile_coefficient_cast,castEndpoint] using I


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def seamDescentGain (q B : ℝ) : ℝ := q/(q-1)*(1-(1/2)*B^(q-2))

theorem seam_shift_scaled {q B t : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) (x : Fin 3 → ℝ)
    (hsep : ∀ i,B+|t*seamGrad q w x|≤|seamArguments x i|) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-
      q*t*(1-(q-1)/2*B^(q-2)*t)*seamGrad q w x^2 := by
  let g := seamGrad q w x
  let s := t*g
  let C := q*(q-1)/2*B^(q-2)
  have hRow (i : Fin 4) :
      moment q (seamArguments x i-s)≤moment q (seamArguments x i)-q*signedMoment q (seamArguments x i)*s+C*s^2 := by
    have h : (B≤seamArguments x i ∧ B≤seamArguments x i+(-s)) ∨
        (seamArguments x i≤ -B ∧ seamArguments x i+(-s)≤ -B) := by
      have H : B+|s|≤|seamArguments x i| := hsep i
      rcases le_total (0:ℝ) (seamArguments x i) with hi | hi
      · rw [abs_of_nonneg hi] at H
        exact Or.inl ⟨by linarith only [H,abs_nonneg s],by linarith only [H,le_abs_self s]⟩
      · rw [abs_of_nonpos hi] at H
        exact Or.inr ⟨by linarith only [H,abs_nonneg s],by linarith only [H,neg_le_abs s]⟩
    have H := moment_taylor_upper_smooth hq hq₂ hB h
    simpa only [C,sub_eq_add_neg,mul_neg,neg_sq] using H
  have H := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hRow i) (hw i))
  have hId (i : Fin 4) :
      w i*(moment q (seamArguments x i)-q*signedMoment q (seamArguments x i)*s+C*s^2)=
        w i*moment q (seamArguments x i)-(q*s)*(w i*signedMoment q (seamArguments x i))+(C*s^2)*w i := by ring
  simp_rw [hId,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hsum,mul_one] at H
  have he : -(q*s)*g+C*s^2= -(q*t*(1-(q-1)/2*B^(q-2)*t))*g^2 := by
    dsimp [s,C]
    ring
  refine ⟨s,?_⟩
  rw [show shiftedMoment q w x 0=(∑ i,w i*moment q (seamArguments x i)) by simp [shiftedMoment]]
  change shiftedMoment q w x s≤(∑ i,w i*moment q (seamArguments x i))-(q*s)*g+C*s^2 at H
  change shiftedMoment q w x s≤(∑ i,w i*moment q (seamArguments x i))-q*t*(1-(q-1)/2*B^(q-2)*t)*g^2
  linarith only [H,he]

theorem seam_shift_with_separation {q B : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) (x : Fin 3 → ℝ)
    (hsep : ∀ i,B+|seamGrad q w x/(q-1)|≤|seamArguments x i|) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-seamDescentGain q B*seamGrad q w x^2 := by
  obtain ⟨s,H⟩ := seam_shift_scaled (t:=1/(q-1)) hq hq₂ hB w hw hsum x (fun i => by
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hsep i)
  have hg : q*(1/(q-1))*(1-(q-1)/2*B^(q-2)*(1/(q-1)))=seamDescentGain q B := by
    unfold seamDescentGain
    field_simp [sub_ne_zero.mpr hq.ne']
  exact ⟨s,by rwa [hg] at H⟩

theorem seam_budget_paid_by_shift {q D e τ d gain : ℝ} {x : Fin 3 → ℝ}
    (hRaw : e*seamDefect q D τ d x≤gain)
    (h : ∃ s,shiftedMoment q (seamWeights e τ d) x s≤shiftedMoment q (seamWeights e τ d) x 0-gain) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  obtain ⟨s,hs⟩ := h
  have h0 := seam_unshifted_defect q D e τ d x
  exact ⟨x 0+x 1-x 2+2*s,seam_budget_of_shift (by linarith only [hs,h0,hRaw])⟩

theorem seam_budget_of_quantitative_defect {q D M e τ d B : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (he : 0≤e) (hB : 0<B) (hW : ∀ i,0≤seamWeights e τ d i)
    (hPay : e*M≤seamDescentGain q B) (x : Fin 3 → ℝ)
    (hSep : ∀ i,B+|seamGrad q (seamWeights e τ d) x/(q-1)|≤|seamArguments x i|)
    (hE : seamDefect q D τ d x≤M*seamGrad q (seamWeights e τ d) x^2) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  have H := seam_shift_with_separation hq hq₂ hB _ hW (seamWeights_sum e τ d) x hSep
  have h1 := mul_le_mul_of_nonneg_left hE he
  have h2 := mul_le_mul_of_nonneg_right hPay (sq_nonneg (seamGrad q (seamWeights e τ d) x))
  exact seam_budget_paid_by_shift (by nlinarith only [h1,h2]) H


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem seam_shift_holder {q A : ℝ} (hq : 1<q) (hq₂ : q≤2) (hA : 2^(2-q)≤A)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) (x : Fin 3 → ℝ) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-
      (q-1)*(|seamGrad q w x|^(q/(q-1))/A^(1/(q-1))) := by
  obtain ⟨s,H⟩ := weighted_moment_descent hq hq₂ hA w (seamArguments x) (fun _ => -1) hw hsum (by simp)
  exact ⟨s,by simpa only [shiftedMoment,seamGrad,one_mul,mul_one,neg_one_mul,mul_neg,neg_mul,Finset.sum_neg_distrib,abs_neg,
    sub_eq_add_neg,neg_zero,add_zero] using H⟩

theorem seam_gradient_budget_holder {q A D e τ d E R G : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hA : 2^(2-q)≤A) (he : 0≤e) (heE : e≤E) (hW : ∀ i,0≤seamWeights e τ d i)
    (hR : 0≤R) (hG : 0≤G) (x : Fin 3 → ℝ)
    (hRaw : seamDefect q D τ d x≤R) (hGrad : G≤|seamGrad q (seamWeights e τ d) x|)
    (hGain : E*R≤(q-1)*(G^(q/(q-1))/A^(1/(q-1)))) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  have H := seam_shift_holder hq hq₂ hA _ hW (seamWeights_sum e τ d) x
  apply seam_budget_paid_by_shift ?_ H
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hp : 0≤q/(q-1) := by positivity
  have hM := Real.rpow_le_rpow hG hGrad hp
  calc
    _ ≤ e*R := mul_le_mul_of_nonneg_left hRaw he
    _ ≤ E*R := mul_le_mul_of_nonneg_right heE hR
    _ ≤ _ := hGain.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hM (Real.rpow_nonneg hA₀.le _)) (sub_nonneg.mpr hq.le))

theorem seam_gradient_budget_smooth {q B D e τ d E R t G U : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (he : 0≤e) (heE : e≤E) (hW : ∀ i,0≤seamWeights e τ d i)
    (hR : 0≤R) (hG : 0≤G) (ht : 0≤t) (x : Fin 3 → ℝ)
    (hRaw : seamDefect q D τ d x≤R) (hGrad : G≤|seamGrad q (seamWeights e τ d) x|)
    (hGrad' : |seamGrad q (seamWeights e τ d) x|≤U) (hSep : ∀ i,B+t*U≤|seamArguments x i|)
    (hStep : (q-1)*B^(q-2)*t≤1) (hGain : E*R≤q*t*G^2/2) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  let g := seamGrad q (seamWeights e τ d) x
  have hsep (i : Fin 4) : B+|t*g|≤|seamArguments x i| := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hGrad' ht) B).trans (hSep i)
  have H := seam_shift_scaled hq hq₂ hB _ hW (seamWeights_sum e τ d) x hsep
  apply seam_budget_paid_by_shift ?_ H
  have hq₀ : 0≤q := zero_le_one.trans hq.le
  have h₂ : (1/2:ℝ)≤1-(q-1)/2*B^(q-2)*t := by nlinarith only [hStep]
  have hM : G^2≤g^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hG] using hGrad)
  calc
    _ ≤ e*R := mul_le_mul_of_nonneg_left hRaw he
    _ ≤ E*R := mul_le_mul_of_nonneg_right heE hR
    _ ≤ q*t*G^2/2 := hGain
    _ = q*t*(1/2)*G^2 := by ring
    _ ≤ q*t*(1/2)*g^2 := mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hq₀ ht)) (sq_nonneg _)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

structure SeamSmoothGain where
  base : ℚ
  step : ℚ
  curvature : ℕ × ℕ

def SeamSmoothGain.Valid (g : SeamSmoothGain) (s : SeamGradientCell) (E lo hi : ℚ) : Prop :=
  let c := powerIntervalFromScaled (1/g.base) g.curvature
  0<g.base ∧ 0≤g.step ∧ 0≤s.rawUpper ∧
  c.Valid (1/g.base) (2-hi) (2-lo) ∧
  g.base+g.step*s.gradientRange.absUpper≤s.separation ∧
  (hi-1)*c.values.hi*g.step≤1 ∧
  E*s.rawUpper≤lo*g.step*s.gradientRange.absLower^2/2

instance (g : SeamSmoothGain) (s : SeamGradientCell) (E lo hi : ℚ) :
    Decidable (g.Valid s E lo hi) := by
  unfold SeamSmoothGain.Valid
  infer_instance

theorem SeamSmoothGain.sound {q D e t d : ℝ} {E lo hi : ℚ}
    {g : SeamSmoothGain} {s : SeamGradientCell} {x : Fin 3 → ℝ}
    (hlo : 1<lo) (hhi : hi<2) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (he : 0≤e) (heE : e≤E) (hw : ∀ i,0≤seamWeights e t d i)
    (valid : g.Valid s E lo hi) (raw : seamDefect q D t d x≤(s.rawUpper:ℝ))
    (grad : s.gradientRange.Contains (seamGrad q (seamWeights e t d) x))
    (sep : ∀ i,(s.separation:ℝ)≤|seamArguments x i|) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  obtain ⟨hbase,hstep,hraw,hpow,hsep,hcurv,hgain⟩ := valid
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h₂ : q≤2 := hh.trans (by exact_mod_cast hhi.le)
  have hB : (0:ℝ)<g.base := by exact_mod_cast hbase
  have ht : (0:ℝ)≤g.step := by exact_mod_cast hstep
  have hR : (0:ℝ)≤s.rawUpper := by exact_mod_cast hraw
  have hG : (0:ℝ)≤s.gradientRange.absLower := by
    exact_mod_cast (le_max_left (0:ℚ) (max s.gradientRange.lo (-s.gradientRange.hi)))
  have pow := PowerIntervalCertificate.sound hpow (sub_pos.mpr hhi)
    (show ((2-hi:ℚ):ℝ)≤2-q by push_cast; linarith only [hh])
    (show 2-q≤((2-lo:ℚ):ℝ) by push_cast; linarith only [hl])
  let c := powerIntervalFromScaled (1/g.base) g.curvature
  have hPow : (g.base:ℝ)^(q-2)≤(c.values.hi:ℝ) := by
    have H := pow.2
    rw [show q-2= -(2-q) by ring,Real.rpow_neg hB.le]
    change (((g.base:ℝ)^(2-q))⁻¹)≤_
    simpa only [c,Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv,Real.inv_rpow hB.le] using H
  have hCurv : (q-1)*(g.base:ℝ)^(q-2)*(g.step:ℝ)≤1 := by
    have hHi : q-1≤(hi:ℝ)-1 := sub_le_sub_right hh 1
    have hProd := mul_le_mul hHi hPow (Real.rpow_nonneg hB.le _) (by linarith only [hHi,hq])
    exact (mul_le_mul_of_nonneg_right hProd ht).trans (by exact_mod_cast hcurv)
  have hGain : (E:ℝ)*(s.rawUpper:ℝ)≤q*(g.step:ℝ)*(s.gradientRange.absLower:ℝ)^2/2 := by
    have H : (E:ℝ)*(s.rawUpper:ℝ)≤(lo:ℝ)*(g.step:ℝ)*(s.gradientRange.absLower:ℝ)^2/2 := by
      exact_mod_cast hgain
    exact H.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl ht) (sq_nonneg _)) (by norm_num))
  exact seam_gradient_budget_smooth hq h₂ hB he heE hw hR hG ht x raw
    (RatInterval.abs_lower_le grad) (RatInterval.abs_le_upper grad)
    (fun i => (show (g.base:ℝ)+(g.step:ℝ)*(s.gradientRange.absUpper:ℝ)≤(s.separation:ℝ)
      by exact_mod_cast hsep).trans (sep i)) hCurv hGain

def SeamHolderGainValid (value denominator : ℕ × ℕ) (s : SeamGradientCell) (E lo hi A : ℚ) : Prop :=
  let x := s.gradientRange.absLower
  let px := powerIntervalFromScaled x value
  let pA := powerIntervalFromScaled A denominator
  0≤s.rawUpper ∧ 0≤px.values.lo ∧
  px.Valid x (hi/(hi-1)) (lo/(lo-1)) ∧ pA.Valid A (1/(hi-1)) (1/(lo-1)) ∧
  E*s.rawUpper≤(lo-1)*(px.values.lo/pA.values.hi)

instance (value denominator : ℕ × ℕ) (s : SeamGradientCell) (E lo hi A : ℚ) :
    Decidable (SeamHolderGainValid value denominator s E lo hi A) := by
  unfold SeamHolderGainValid
  infer_instance

theorem seam_holder_gain_sound {q D e t d : ℝ} {E lo hi A : ℚ}
    {value denominator : ℕ × ℕ} {s : SeamGradientCell} {x : Fin 3 → ℝ}
    (hlo : 1<lo) (hhi : hi<2) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hA : 2^(2-q)≤(A:ℝ))
    (he : 0≤e) (heE : e≤E) (hw : ∀ i,0≤seamWeights e t d i)
    (valid : SeamHolderGainValid value denominator s E lo hi A)
    (raw : seamDefect q D t d x≤(s.rawUpper:ℝ))
    (grad : s.gradientRange.Contains (seamGrad q (seamWeights e t d) x)) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  obtain ⟨hraw,hvalue,hp,hpA,hgain⟩ := valid
  have hL : (1:ℝ)<lo := by exact_mod_cast hlo
  have hq := hL.trans_le hl
  have hH := hq.trans_le hh
  have hHr : (1:ℚ)<hi := by exact_mod_cast hH
  have h₂ : q≤2 := hh.trans (by exact_mod_cast hhi.le)
  have hR : (0:ℝ)≤s.rawUpper := by exact_mod_cast hraw
  have hG : (0:ℝ)≤s.gradientRange.absLower := by
    exact_mod_cast (le_max_left (0:ℚ) (max s.gradientRange.lo (-s.gradientRange.hi)))
  have hA' : (0:ℝ)<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  let px := powerIntervalFromScaled s.gradientRange.absLower value
  let pA := powerIntervalFromScaled A denominator
  have p₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (sub_pos.mpr hq) (sub_le_sub_right hh 1)
  have p₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (sub_pos.mpr hL) (sub_le_sub_right hl 1)
  have hFrac {b : ℝ} (hb : 1<b) : b/(b-1)=1+1/(b-1) := by
    field_simp [sub_ne_zero.mpr hb.ne']
    ring
  have hPx := PowerIntervalCertificate.sound hp (div_pos (zero_lt_one.trans hHr) (sub_pos.mpr hHr))
    (show ((hi/(hi-1):ℚ):ℝ)≤q/(q-1) by push_cast; rw [hFrac hH,hFrac hq]; grw [p₁])
    (show q/(q-1)≤((lo/(lo-1):ℚ):ℝ) by push_cast; rw [hFrac hq,hFrac hL]; grw [p₂])
  have hPa := PowerIntervalCertificate.sound hpA (one_div_pos.mpr (sub_pos.mpr hHr))
    (show ((1/(hi-1):ℚ):ℝ)≤1/(q-1) by push_cast; exact p₁)
    (show 1/(q-1)≤((1/(lo-1):ℚ):ℝ) by push_cast; exact p₂)
  have hP₀ : (0:ℝ)<(A:ℝ)^(1/(q-1)) := Real.rpow_pos_of_pos hA' _
  have hV : (0:ℝ)≤px.values.lo := by exact_mod_cast hvalue
  have hDiv := (div_le_div_of_nonneg_left hV hP₀ hPa.2).trans
    (div_le_div_of_nonneg_right hPx.1 hP₀.le)
  have hGain : (E:ℝ)*(s.rawUpper:ℝ)≤(q-1)*((s.gradientRange.absLower:ℝ)^(q/(q-1))/(A:ℝ)^(1/(q-1))) := by
    have H : (E:ℝ)*(s.rawUpper:ℝ)≤((lo:ℝ)-1)*((px.values.lo:ℝ)/(pA.values.hi:ℝ)) := by exact_mod_cast hgain
    exact H.trans (mul_le_mul (sub_le_sub_right hl 1) hDiv
      (div_nonneg hV (hP₀.trans_le hPa.2).le) (sub_nonneg.mpr hq.le))
  exact seam_gradient_budget_holder hq h₂ hA he heE hw hR hG x raw (RatInterval.abs_lower_le grad) hGain


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

structure SeamCornerConfig where
  transfer : ℚ
  exponentLo : ℚ
  exponentHi : ℚ
  diagonalDistance : ℚ
  holderConstant : ℚ
  holderDenominator : ℕ × ℕ

inductive SeamCornerLeaf where
  | diagonal
  | omitted (powers : Fin 4 → PackedPowerRow)
  | direct (trial : RayTrial) (powers : Fin (4+3) → PackedPowerRow)
  | smooth (gradient : SeamGradientCell) (gain : SeamSmoothGain)
  | holder (gradient : SeamGradientCell) (power : ℕ × ℕ)

def SeamCornerLeaf.requiresDiagonal : SeamCornerLeaf → Bool
  | .diagonal => true
  | _ => false

def SeamCornerLeaf.check (c : SeamCornerConfig) (p : SeamParameterBox) (r : RayRectangle)
    (main : Fin 3) : SeamCornerLeaf → Bool
  | .diagonal =>
    decide (0≤c.diagonalDistance ∧
      1-c.diagonalDistance≤r.horizontal.lo ∧ r.horizontal.hi≤1 ∧
      1-c.diagonalDistance≤r.vertical.lo ∧ r.vertical.hi≤1)
  | .omitted data =>
    let profiles := seamCornerProfiles c.transfer p
    decide (profiles.Forall RayProfile.OmittedCoherent) &&
      decide (OmittedCornerValid r main c.exponentLo c.exponentHi data profiles)
  | .direct trial data =>
    (rayLeafFromScaled trial data r main).check r main c.exponentLo c.exponentHi (seamCornerProfiles c.transfer p)
  | .smooth gradient gain =>
    decide (gradient.Valid p r main c.transfer c.exponentLo c.exponentHi) &&
      decide (gain.Valid gradient (p 2).hi c.exponentLo c.exponentHi)
  | .holder gradient power =>
    decide (gradient.Valid p r main c.transfer c.exponentLo c.exponentHi) &&
      decide (SeamHolderGainValid power c.holderDenominator gradient (p 2).hi
        c.exponentLo c.exponentHi c.holderConstant)

theorem SeamCornerLeaf.soundOptional {q e t d x y : ℝ} {p : SeamParameterBox} {r : RayRectangle}
    {c : SeamCornerConfig} {main : Fin 3} {data : SeamCornerLeaf}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤q) (hh : q≤(c.exponentHi:ℝ))
    (hA : 2^(2-q)≤(c.holderConstant:ℝ)) (hp : p.Contains ![t,d,e])
    (he : 0≤e) (hw : ∀ i,0≤seamWeights e t d i)
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (diag : data.requiresDiagonal=true → ∀ a : Fin 3 → ℝ, (∀ i,a i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
      ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) a h)
    (H : data.check c p r main=true) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) (rayPoint main x y) h := by
  have heP : (p 2).Contains e := hp 2
  cases data with
  | diagonal =>
    simp only [SeamCornerLeaf.check,decide_eq_true_eq] at H
    obtain ⟨h0,hxl,hxh,hyl,hyh⟩ := H
    have h0' : (0:ℝ)≤c.diagonalDistance := by exact_mod_cast h0
    refine diag rfl _ (rayPoint_mem_same_interval (by linarith only [h0']) le_rfl ⟨?_,?_⟩ ⟨?_,?_⟩)
    · exact (show 1-(c.diagonalDistance:ℝ)≤(r.horizontal.lo:ℝ) by exact_mod_cast hxl).trans hx.1
    · exact hx.2.trans (by exact_mod_cast hxh)
    · exact (show 1-(c.diagonalDistance:ℝ)≤(r.vertical.lo:ℝ) by exact_mod_cast hyl).trans hy.1
    · exact hy.2.trans (by exact_mod_cast hyh)
  | omitted powers =>
    simp only [SeamCornerLeaf.check,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨h,hs⟩ := adaptiveCornerCheck_omitted powers hlo hl hh H.1 H.2 x y hx hy
    exact ⟨h,seam_corner_profiles_sound _ hp hs⟩
  | direct trial powers =>
    have V := RayTree.valid_of_check (tree:=.leaf (rayLeafFromScaled trial powers r main))
      (r:=r) (main:=main) (lo:=c.exponentLo) (hi:=c.exponentHi)
      (profiles:=seamCornerProfiles c.transfer p) H
    obtain ⟨h,hs⟩ := RayTree.sound V hlo hl hh hx hy
    exact ⟨h,seam_corner_profiles_sound _ hp hs⟩
  | smooth gradient gain =>
    simp only [SeamCornerLeaf.check,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨raw,grad,sep⟩ := SeamGradientCell.bounds hlo hl hh H.1 hp hx hy
    exact SeamSmoothGain.sound hlo hhi hl hh he heP.2 hw H.2 raw grad sep
  | holder gradient power =>
    simp only [SeamCornerLeaf.check,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨raw,grad,_⟩ := SeamGradientCell.bounds hlo hl hh H.1 hp hx hy
    exact seam_holder_gain_sound hlo hhi hl hh hA he heP.2 hw H.2 raw grad

inductive SeamCornerTree where
  | leaf (data : SeamCornerLeaf)
  | ray (axis : Bool) (left right : SeamCornerTree)
  | parameter (axis : Fin 3) (left right : SeamCornerTree)

def SeamCornerTree.requiresDiagonal : SeamCornerTree → Bool
  | .leaf data => data.requiresDiagonal
  | .ray _ left right | .parameter _ left right => left.requiresDiagonal || right.requiresDiagonal

def SeamCornerTree.check (c : SeamCornerConfig) (p : SeamParameterBox) (r : RayRectangle)
    (main : Fin 3) : SeamCornerTree → Bool
  | .leaf data => data.check c p r main
  | .ray axis left right =>
    left.check c p (r.half axis false) main && right.check c p (r.half axis true) main
  | .parameter axis left right =>
    left.check c (p.half axis false) r main && right.check c (p.half axis true) r main

theorem SeamCornerTree.soundOptional {q e t d x y : ℝ} {p : SeamParameterBox} {r : RayRectangle}
    {c : SeamCornerConfig} {main : Fin 3} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤q) (hh : q≤(c.exponentHi:ℝ))
    (hA : 2^(2-q)≤(c.holderConstant:ℝ)) (hp : p.Contains ![t,d,e])
    (he : 0≤e) (hw : ∀ i,0≤seamWeights e t d i)
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (diag : data.requiresDiagonal=true → ∀ a : Fin 3 → ℝ, (∀ i,a i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
      ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) a h)
    (H : data.check c p r main=true) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) (rayPoint main x y) h := by
  induction data generalizing p r with
  | leaf leaf => exact SeamCornerLeaf.soundOptional hlo hhi hl hh hA hp he hw hx hy diag H
  | ray axis left right ihL ihR =>
    rw [SeamCornerTree.check,Bool.and_eq_true] at H
    obtain ⟨side,hx,hy⟩ := RayRectangle.half_covers hx hy axis
    cases side
    · exact ihL hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.1
    · exact ihR hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.2
  | parameter axis left right ihL ihR =>
    rw [SeamCornerTree.check,Bool.and_eq_true] at H
    obtain ⟨side,hp⟩ := SeamParameterBox.half_covers hp axis
    cases side
    · exact ihL hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.1
    · exact ihR hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.2

theorem SeamCornerTree.sound {q e t d x y : ℝ} {p : SeamParameterBox} {r : RayRectangle}
    {c : SeamCornerConfig} {main : Fin 3} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤q) (hh : q≤(c.exponentHi:ℝ))
    (hA : 2^(2-q)≤(c.holderConstant:ℝ)) (hp : p.Contains ![t,d,e])
    (he : 0≤e) (hw : ∀ i,0≤seamWeights e t d i)
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (diag : ∀ a : Fin 3 → ℝ, (∀ i,a i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
      ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) a h)
    (H : data.check c p r main=true) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) (rayPoint main x y) h :=
  SeamCornerTree.soundOptional hlo hhi hl hh hA hp he hw hx hy (fun _ => diag) H


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

def SeamCornerChart (q D : ℝ) (p : SeamParameterBox) (main : Fin 3) (r : RayRectangle) : Prop :=
  ∀ e t d : ℝ, p.Contains ![t,d,e] → ∀ x y, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients D e t d) (rayPoint main x y) h

theorem seam_corner_chart_half {q D : ℝ} {p : SeamParameterBox} {main : Fin 3} {r : RayRectangle}
    (axis : Bool)
    (left : SeamCornerChart q D p main (r.half axis false))
    (right : SeamCornerChart q D p main (r.half axis true)) :
    SeamCornerChart q D p main r := by
  intro e t d hp x y hx hy
  obtain ⟨side,hx,hy⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact left e t d hp x y hx hy
  · exact right e t d hp x y hx hy

deriving instance DecidableEq for RatInterval
deriving instance DecidableEq for RayRectangle

theorem seam_corner_chart_half_eq {q D : ℝ} {p : SeamParameterBox} {main : Fin 3}
    {r leftBox rightBox : RayRectangle} (axis : Bool)
    (lower : r.half axis false=leftBox) (upper : r.half axis true=rightBox)
    (left : SeamCornerChart q D p main leftBox)
    (right : SeamCornerChart q D p main rightBox) :
    SeamCornerChart q D p main r := by
  rw [←lower] at left
  rw [←upper] at right
  exact seam_corner_chart_half axis left right

def seamNearHalfBox (t₀ t₁ : ℚ) : SeamParameterBox :=
  ![⟨t₀,t₁⟩,⟨0,1/100⟩,⟨0,1/100⟩]

theorem seam_critical_holder_constant : (2:ℝ)^(2-criticalQ)=4/3 := by
  have h : (2:ℝ)^criticalQ=3 := by
    have hh := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
    rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
      show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [hh],
      Real.exp_log (show (0:ℝ)<3 by norm_num)]
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),h]
  norm_num

theorem seam_critical_chart_conditional {c : SeamCornerConfig} {a b : ℚ} {main : Fin 3}
    {r : RayRectangle} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤criticalQ) (hh : criticalQ≤(c.exponentHi:ℝ))
    (hA : 4/3≤c.holderConstant) (ha : 0<a) (hb : b≤1/2)
    (certificate : data.check c (seamNearHalfBox a b) r main=true)
    (localDiagonal : data.requiresDiagonal=true → ∀ e t d : ℝ,
      (seamNearHalfBox a b).Contains ![t,d,e] →
      ∀ z : Fin 3 → ℝ, (∀ i,z i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
        ∃ h,RayBudget criticalQ (seamWeights e t d) (seamCoefficients c.transfer e t d) z h) :
    SeamCornerChart criticalQ c.transfer (seamNearHalfBox a b) main r := by
  intro e t d hp x y hx hy
  have he : e∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : d∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  have ht : t∈Icc (a:ℝ) (b:ℝ) := hp 0
  have ht₀ : 0≤t := (show (0:ℝ)<a by exact_mod_cast ha).le.trans ht.1
  have ht₁ : t≤1 := ht.2.trans (show (b:ℝ)≤1 by exact_mod_cast (hb.trans (by norm_num)))
  have hA' : (2:ℝ)^(2-criticalQ)≤(c.holderConstant:ℝ) := by
    rw [seam_critical_holder_constant]
    have H : ((4/3:ℚ):ℝ)≤(c.holderConstant:ℝ) := Rat.cast_le.mpr hA
    simpa only [Rat.cast_div,Rat.cast_ofNat] using H
  exact SeamCornerTree.soundOptional hlo hhi hl hh hA' hp he.1
    (seamWeights_nonneg he.1 (he.2.trans (by norm_num)) ht₀ ht₁ hd.1 (hd.2.trans (by norm_num)))
    hx hy (fun required => localDiagonal required e t d hp) certificate

theorem seam_near_half_budget_of_charts {a b D : ℚ}
    (aPos : 0<a) (bHalf : b≤1/2) (Dnonneg : 0≤D) (Dcap : D≤100)
    (H : ∀ main, SeamCornerChart criticalQ D (seamNearHalfBox a b) main RayRectangle.root)
    (e t d : ℝ) (hp : (seamNearHalfBox a b).Contains ![t,d,e]) :
    ScalarBudget criticalQ (seamWeights e t d) 1 := by
  have he : e∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : d∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  have ht : t∈Icc (a:ℝ) (b:ℝ) := hp 0
  have ht₀ : 0≤t := (show (0:ℝ)<a by exact_mod_cast aPos).le.trans ht.1
  have ht₁ : t≤1 := ht.2.trans (show (b:ℝ)≤1 by exact_mod_cast (bHalf.trans (by norm_num)))
  have hD : (0:ℝ)≤D := by exact_mod_cast Dnonneg
  have hDD : (D:ℝ)*d≤1 := by
    have h := mul_le_mul_of_nonneg_right (show (D:ℝ)≤100 by exact_mod_cast Dcap) hd.1
    linarith only [h,hd.2]
  have hα := seamCoefficients_nonneg hD he.1 (he.2.trans (by norm_num))
    ht₀ ht₁ hd.1 (hd.2.trans (by norm_num)) hDD
  refine ⟨seamCoefficients D e t d,hα,(seamCoefficients_sum D e t d).le,?_⟩
  intro x
  by_cases hx : x=0
  · subst x
    have hc (i : Fin 4) : signCenters (0:ℝ) 0 0 i=0 := by
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    exact ⟨0,by simp [moment,hc,Real.zero_rpow (zero_lt_one.trans criticalQ_between_one_two.1).ne']⟩
  obtain ⟨z,i,u,v,hu,hv,hx⟩ := ray_normalize x hx
  obtain ⟨s,hs⟩ := H i e t d hp u v
    (by simpa [RayRectangle.root,RatInterval.Contains] using abs_le.mp hu)
    (by simpa [RayRectangle.root,RatInterval.Contains] using abs_le.mp hv)
  exact ⟨z*s,hx.symm ▸ hs.scale z⟩

theorem seam_near_half_budget_from_parameters
    (H : ∀ e t d : ℝ, e∈Icc 0 (1/100) → t∈Icc (77/500) (1/2) → d∈Icc 0 (1/100) →
      ScalarBudget criticalQ (seamWeights e t d) 1)
    (w : Fin 4 → ℝ) (hs : (∑ i,w i)=1) (he0 : 0<w 3) (_ : w 3≤w 2)
    (h21 : w 2≤w 1) (_ : w 1≤w 0) (hw : w 0≤1/2) (hw' : 49/100≤w 0)
    (he1 : w 3≤1/100) (hedge : 87/1000<w 2+w 3) :
    ScalarBudget criticalQ w 1 := by
  let e := w 3
  let d := 1/2-w 0
  let z := 1/2+d-e
  let t := w 2/z
  have hd : d∈Icc (0:ℝ) (1/100) :=
    ⟨by dsimp [d]; linarith only [hw],by dsimp [d]; linarith only [hw']⟩
  have he : e∈Icc (0:ℝ) (1/100) := ⟨he0.le,he1⟩
  have hz : 0<z := by dsimp [z]; linarith only [hd.1,he.2]
  rw [Fin.sum_univ_four] at hs
  have hz' : z=w 1+w 2 := by dsimp [z,d,e]; linarith only [hs]
  have ht : t∈Icc (77/500:ℝ) (1/2) := by
    constructor
    · apply (le_div_iff₀ hz).2
      dsimp [z]
      linarith only [hedge,hd.2,he.2,show e=w 3 from rfl]
    · apply (div_le_iff₀ hz).2
      rw [hz']
      linarith only [h21]
  have hwEq : seamWeights e t d=w := by
    have hzt : z*t=w 2 := by
      unfold t
      rw [mul_div_cancel₀ _ hz.ne']
    funext i
    fin_cases i
    · change 1/2-d=w 0
      dsimp [d]
      ring
    · change z*(1-t)=w 1
      linarith only [hz',hzt]
    · exact hzt
    · rfl
  exact hwEq ▸ H e t d he ht hd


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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def pairedMomentResidual (q C t a b c : ℝ) : ℝ :=
  (1-C)*moment q c+moment q (a+b-c)-
    (1-C*t)*moment q a-(1-C*(1-t))*moment q b

theorem pairedMomentResidual_neg (q C t a b c : ℝ) :
    pairedMomentResidual q C t (-a) (-b) (-c)=pairedMomentResidual q C t a b c := by
  unfold pairedMomentResidual
  rw [show -a + -b - -c= -(a+b-c) by ring]
  simp only [moment,abs_neg]

/-- Two complementary interpolation points give one joint Jensen gap. -/
theorem pairedMomentResidual_le_jensen {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b) :
    pairedMomentResidual q C t a b c ≤
      C*(t-θ)*(moment q a-moment q b)-
        q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
  have H₀ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb hθ hθ₁
  have H₁ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb
    (sub_nonneg.mpr hθ₁) (sub_le_self 1 hθ)
  simp only [Real.one_rpow,mul_one,sub_sub_cancel] at H₀ H₁
  change q*(q-1)/2*θ*(1-θ)*(b-a)^2≤
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) at H₀
  rw [←hc] at H₀
  rw [show (1-θ)*a+θ*b=a+b-c by rw [hc]; ring] at H₁
  have H := add_le_add (mul_le_mul_of_nonneg_left H₀ (sub_nonneg.mpr hC)) H₁
  unfold pairedMomentResidual
  linarith only [H]

theorem pairedMomentResidual_nonpos_of_convex_wedge {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC₀ : 0≤C) (hC₁ : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b)
    (hw : (t≤θ ∧ |b|≤|a|) ∨ (θ≤t ∧ |a|≤|b|)) :
    pairedMomentResidual q C t a b c≤0 := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have gap : 0≤q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
    have hC₂ : 0≤2-C := by linarith only [hC₁]
    positivity
  have mismatch : C*(t-θ)*(moment q a-moment q b)≤0 := by
    rcases hw with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₀ (sub_nonpos.mpr ht))
        (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hm hq₀))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₀ (sub_nonneg.mpr ht))
        (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg a) hm hq₀))
  exact (pairedMomentResidual_le_jensen hq hq₂ hC₁ ha hb hθ hθ₁ hc).trans
    (sub_nonpos.mpr (mismatch.trans gap))

private theorem moment_abs_difference_le_sub {q a b : ℝ} (hq : 1<q)
    (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*|a-b| := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have bound (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : ‖q*signedMoment q z‖≤q := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq₀]
    refine mul_le_of_le_one_right hq₀ ?_
    unfold signedMoment
    split
    · rename_i h
      rw [abs_of_nonneg (Real.rpow_nonneg h _)]
      exact Real.rpow_le_one h hz.2 (sub_nonneg.mpr hq.le)
    · rename_i h
      have hneg : 0≤-z := neg_nonneg.mpr (le_of_not_ge h)
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hneg _)]
      exact Real.rpow_le_one hneg (neg_le.mp hz.1) (sub_nonneg.mpr hq.le)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_moment hq z).hasDerivWithinAt) bound (convex_Icc (-1:ℝ) 1)
    (abs_le.mp hb) (abs_le.mp ha)

theorem moment_abs_difference_le {q a b : ℝ} (hq : 1<q) (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*min |a-b| |a+b| := by
  rw [mul_min_of_nonneg _ _ (zero_lt_one.trans hq).le]
  refine le_min (moment_abs_difference_le_sub hq ha hb) ?_
  simpa only [moment,abs_neg,sub_neg_eq_add] using
    (moment_abs_difference_le_sub hq ha (show |-b|≤1 by simpa only [abs_neg] using hb))

private theorem capped_product_le {C Cmax q δ s m g : ℝ} (hC : 0≤C) (hCmax : C≤Cmax)
    (hq : 0≤q) (hm : 0≤m) (hm' : m≤q*δ) (hg : 0≤g) (hs : Cmax*s*δ≤g) :
    C*s*m≤q*g := by
  by_cases hsign : 0≤s
  · calc
      _ ≤ (Cmax*s)*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hsign) hm
      _ ≤ (Cmax*s)*(q*δ) :=
        mul_le_mul_of_nonneg_left hm' (mul_nonneg (hC.trans hCmax) hsign)
      _ = q*(Cmax*s*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hq
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hsign)) hm).trans (mul_nonneg hq hg)

/-- Certify the fixed center with rational data for the two possible signs of the mismatch. -/
theorem pairedMomentResidual_nonpos_of_order {q C Cmax t tLo tHi a b c κ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : 0≤C) (hCmax : C≤Cmax) (hC₁ : Cmax≤1)
    (ha : |a|≤1) (hb : |b|≤1) (hbc : b≤c) (hca : c≤a)
    (htLo : tLo≤t) (htHi : t≤tHi) (hκ : 0≤κ) (hκq : κ≤q-1)
    (hFirst : 0<a+b →
      Cmax*(tHi*(a-b)-(c-b))≤(2-Cmax)*κ/2*(c-b)*(a-c))
    (hSecond : a+b<0 →
      Cmax*((c-b)-tLo*(a-b))≤(2-Cmax)*κ/2*(c-b)*(a-c)) :
    pairedMomentResidual q C t a b c≤0 := by
  rcases (hbc.trans hca).eq_or_lt with hab | hab
  · have hc := le_antisymm hca (hab ▸ hbc)
    subst a
    subst c
    rw [pairedMomentResidual,add_sub_cancel_right]
    ring_nf <;> exact le_rfl
  let δ := a-b
  let θ := (c-b)/δ
  let g := (2-Cmax)*κ/2*(c-b)*(a-c)
  have hδ : 0<δ := sub_pos.mpr hab
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hbc) hδ.le
  have hθ₁ : θ≤1 := (div_le_one hδ).mpr (sub_le_sub_right hca b)
  have hθδ : θ*δ=c-b := div_mul_cancel₀ _ hδ.ne'
  have hc : c=θ*a+(1-θ)*b := by
    calc
      c = b+(c-b) := by ring
      _ = b+θ*δ := by rw [hθδ]
      _ = _ := by dsimp only [δ]; ring
  have hv : (1-θ)*δ=a-c := by
    calc
      _ = δ-θ*δ := by ring
      _ = _ := by rw [hθδ]; dsimp only [δ]; ring
  have hdist : θ*(1-θ)*(a-b)^2=(c-b)*(a-c) := by
    change θ*(1-θ)*δ^2=_
    rw [show θ*(1-θ)*δ^2=(θ*δ)*((1-θ)*δ) by ring,hθδ,hv]
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have hdelta : |moment q a-moment q b|≤q*δ := by
    simpa only [δ,abs_of_pos (sub_pos.mpr hab)] using moment_abs_difference_le_sub hq ha hb
  have hCmax₀ := hC.trans hCmax
  have hg : 0≤g := by
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hC₁]) hκ)
      (by norm_num)) (sub_nonneg.mpr hbc)) (sub_nonneg.mpr hca)
  have hmismatch : C*(t-θ)*(moment q a-moment q b)≤q*g := by
    rcases lt_trichotomy 0 (a+b) with hsign | hsign | hsign
    · have hmag : |b|≤|a| := abs_le.mpr
        ⟨(neg_le_neg (le_abs_self a)).trans (by linarith only [hsign]),
          hab.le.trans (le_abs_self a)⟩
      have hm : 0≤moment q a-moment q b :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hmag hq₀)
      have hs : Cmax*(t-θ)*δ≤g := by
        calc
          _ = Cmax*(t*δ-(c-b)) := by
            rw [mul_assoc,show (t-θ)*δ=t*δ-θ*δ by ring,hθδ]
          _ ≤ Cmax*(tHi*δ-(c-b)) := by gcongr
          _ ≤ _ := hFirst hsign
      exact capped_product_le hC hCmax hq₀ hm (by simpa only [abs_of_nonneg hm] using hdelta) hg hs
    · have hs : a= -b := by linarith only [hsign]
      have hm : moment q a=moment q b := by simp only [hs,moment,abs_neg]
      simpa only [hm,sub_self,mul_zero] using mul_nonneg hq₀ hg
    · have hmag : |a|≤|b| := abs_le.mpr
        ⟨(neg_abs_le b).trans hab.le,(show a≤ -b by linarith only [hsign]).trans (neg_le_abs b)⟩
      have hm : 0≤moment q b-moment q a :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hmag hq₀)
      have hm' : moment q b-moment q a≤q*δ := by
        have E : moment q a-moment q b= -(moment q b-moment q a) := by ring
        simpa only [E,abs_neg,abs_of_nonneg hm] using hdelta
      have hs : Cmax*(θ-t)*δ≤g := by
        calc
          _ = Cmax*((c-b)-t*δ) := by
            rw [mul_assoc,show (θ-t)*δ=θ*δ-t*δ by ring,hθδ]
          _ ≤ Cmax*((c-b)-tLo*δ) := by gcongr
          _ ≤ _ := hSecond hsign
      calc
        _ = C*(θ-t)*(moment q b-moment q a) := by ring
        _ ≤ _ := capped_product_le hC hCmax hq₀ hm hm' hg hs
  have hbudget : q*g≤q*(q-1)*(2-C)/2*((c-b)*(a-c)) := by
    dsimp only [g]
    have hscale : (2-Cmax)*κ≤(2-C)*(q-1) :=
      mul_le_mul (by linarith only [hCmax]) hκq hκ (by linarith only [hCmax,hC₁])
    have hprod := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca)
    calc
      _ = q*((2-Cmax)*κ/2*((c-b)*(a-c))) := by ring
      _ ≤ q*((2-C)*(q-1)/2*((c-b)*(a-c))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hscale (by norm_num)) hprod) hq₀
      _ = _ := by ring
  have H := pairedMomentResidual_le_jensen (t:=t) hq hq₂ (hCmax.trans hC₁) ha hb hθ hθ₁ hc
  rw [hdist] at H
  exact H.trans (sub_nonpos.mpr (hmismatch.trans hbudget))

def pairedQuadratic (α β γ η ζ a b c : ℝ) : ℝ :=
  α*(c-b)*(a-c)+β*a+γ*b+η*c+ζ

private theorem concaveOn_pairedQuadratic_left (α β γ η ζ b c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun a => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_right (α β γ η ζ a c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun b => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_middle (α β γ η ζ a b l h : ℝ) (hα : 0≤α) :
    ConcaveOn ℝ (Icc l h) (fun c => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  calc
    _ ≤ s*pairedQuadratic α β γ η ζ a b x+t*pairedQuadratic α β γ η ζ a b y+
          α*s*t*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [pairedQuadratic]
      rw [show t=1-s by linarith only [hst]]
      ring

private theorem nonneg_of_interval_endpoints {f : ℝ → ℝ} {l h x : ℝ}
    (hc : ConcaveOn ℝ (Icc l h) f) (hx : x∈Icc l h) (hl : 0≤f l) (hh : 0≤f h) :
    0≤f x := by
  have hlo : l≤h := hx.1.trans hx.2
  exact (le_min hl hh).trans (hc.min_le_of_mem_Icc ⟨le_rfl,hlo⟩ ⟨hlo,le_rfl⟩ hx)

/-- A singleton interval fixes one ray coordinate, leaving four rectangle corners. -/
theorem pairedQuadratic_nonneg_of_corners {α β γ η ζ a b c aLo aHi bLo bHi cLo cHi : ℝ}
    (hα : 0≤α) (ha : a∈Icc aLo aHi) (hb : b∈Icc bLo bHi) (hc : c∈Icc cLo cHi)
    (corners : ∀ x y z : ℝ, (x=aLo ∨ x=aHi) → (y=bLo ∨ y=bHi) → (z=cLo ∨ z=cHi) →
      0≤pairedQuadratic α β γ η ζ x y z) :
    0≤pairedQuadratic α β γ η ζ a b c := by
  have alongC (x y : ℝ) (hx : x=aLo ∨ x=aHi) (hy : y=bLo ∨ y=bHi) :
      0≤pairedQuadratic α β γ η ζ x y c :=
    nonneg_of_interval_endpoints (f:=fun z => pairedQuadratic α β γ η ζ x y z)
      (concaveOn_pairedQuadratic_middle α β γ η ζ x y cLo cHi hα) hc
      (corners x y cLo hx hy (Or.inl rfl)) (corners x y cHi hx hy (Or.inr rfl))
  have alongB (x : ℝ) (hx : x=aLo ∨ x=aHi) :
      0≤pairedQuadratic α β γ η ζ x b c :=
    nonneg_of_interval_endpoints (f:=fun y => pairedQuadratic α β γ η ζ x y c)
      (concaveOn_pairedQuadratic_right α β γ η ζ x c bLo bHi) hb
      (alongC x bLo hx (Or.inl rfl)) (alongC x bHi hx (Or.inr rfl))
  exact nonneg_of_interval_endpoints (f:=fun x => pairedQuadratic α β γ η ζ x b c)
    (concaveOn_pairedQuadratic_left α β γ η ζ b c aLo aHi) ha
    (alongB aLo (Or.inl rfl)) (alongB aHi (Or.inr rfl))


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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem seam_chart_parameter_half_eq {q D : ℝ} {p p₀ p₁ : SeamParameterBox} {main : Fin 3}
    {r : RayRectangle} (axis : Fin 3)
    (lower : ∀ i, p.half axis false i=p₀ i) (upper : ∀ i, p.half axis true i=p₁ i)
    (left : SeamCornerChart q D p₀ main r) (right : SeamCornerChart q D p₁ main r) :
    SeamCornerChart q D p main r := by
  have E₀ : p.half axis false=p₀ := funext lower
  have E₁ : p.half axis true=p₁ := funext upper
  intro e t d hp x y hx hy
  obtain ⟨side,hp⟩ := SeamParameterBox.half_covers hp axis
  cases side
  · exact left e t d (E₀ ▸ hp) x y hx hy
  · exact right e t d (E₁ ▸ hp) x y hx hy

theorem seam_budget_of_paired {q D e t d : ℝ} {z : Fin 3 → ℝ}
    (he : 0≤e) (H : pairedMomentResidual q (D*d) t (z 0) (z 1) (z 2)≤0) :
    ∃ h, RayBudget q (seamWeights e t d) (seamCoefficients D e t d) z h := by
  have E : seamDefect q D t d z=pairedMomentResidual q (D*d) t (z 0) (z 1) (z 2) := by
    unfold seamDefect pairedMomentResidual
    rw [show z 2-z 0-z 1= -(z 0+z 1-z 2) by ring,moment_even]
    ring
  have hDefect : seamDefect q D t d z≤0 := E.trans_le H
  have H' := mul_nonpos_of_nonneg_of_nonpos he hDefect
  rw [←seam_unshifted_defect] at H'
  refine ⟨z 0+z 1-z 2+2*0,seam_budget_of_shift (s:=0) (sub_nonpos.mp H')⟩

theorem seam_critical_chart_restricted_numeric {c : SeamCornerConfig} {a b : ℚ}
    {p : SeamParameterBox} {main : Fin 3} {r : RayRectangle} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤criticalQ) (hh : criticalQ≤(c.exponentHi:ℝ))
    (hA : 4/3≤c.holderConstant) (ha : 0≤a) (hb : b≤1)
    (inside : ∀ i : Fin 3, ((seamNearHalfBox a b) i).lo≤(p i).lo ∧
      (p i).hi≤((seamNearHalfBox a b) i).hi)
    (certificate : data.check c p r main=true)
    (localDiagonal : data.requiresDiagonal=true → ∀ e t d : ℝ,
      (seamNearHalfBox a b).Contains ![t,d,e] →
      ∀ z : Fin 3 → ℝ, (∀ i,z i∈Set.Icc (1-(c.diagonalDistance:ℝ)) 1) →
        ∃ h, RayBudget criticalQ (seamWeights e t d) (seamCoefficients c.transfer e t d) z h) :
    SeamCornerChart criticalQ c.transfer p main r := by
  intro e t d hp x y hx hy
  have hroot : (seamNearHalfBox a b).Contains ![t,d,e] := fun i =>
    ⟨(Rat.cast_le.mpr (inside i).1).trans (hp i).1,(hp i).2.trans (Rat.cast_le.mpr (inside i).2)⟩
  have he : 0≤e ∧ e≤1/100 := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hroot 2
  have hd : 0≤d ∧ d≤1/100 := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hroot 1
  have ht : (a:ℝ)≤t ∧ t≤(b:ℝ) := hroot 0
  have hA' : 2^(2-criticalQ)≤(c.holderConstant:ℝ) := by
    rw [seam_critical_holder_constant]
    have H : ((4/3:ℚ):ℝ)≤(c.holderConstant:ℝ) := Rat.cast_le.mpr hA
    simpa only [Rat.cast_div,Rat.cast_ofNat] using H
  have ha' : (0:ℝ)≤(a:ℝ) := by exact_mod_cast ha
  have hWeight := seamWeights_nonneg he.1 (he.2.trans (by norm_num))
    (ha'.trans ht.1) (ht.2.trans (by exact_mod_cast hb))
    hd.1 (hd.2.trans (by norm_num))
  exact SeamCornerTree.soundOptional hlo hhi hl hh hA' hp he.1 hWeight hx hy
    (fun h => localDiagonal h e t d hroot) certificate

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B1110111011000

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_1110111011000 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(13/16:ℚ),(53/64:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3468465/4194304:ℚ) (7399541193748,7399541193766) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (3347279/4194304:ℚ) (6993980334282,6993980334302) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (4133711/4194304:ℚ) (9771997864313,9771997864318) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw3,pw3]⟩

private def pw4 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (28010027/33554432:ℚ) (7510715371751,7510715371768) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (27040213/33554432:ℚ) (7102740674959,7102740674978) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33331669/33554432:ℚ) (9894981146418,9894981146421) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32807381/33554432:ℚ) (9649431214231,9649431214236) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw4,![pw5,pw6,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (28246621/33554432:ℚ) (7611515447312,7611515447329) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (27327907/33554432:ℚ) (7222887702805,7222887702824) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (32570787/33554432:ℚ) (9539369836513,9539369836519) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33619363/33554432:ℚ) (10030687877907,10030687877910) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw0,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (28456107/33554432:ℚ) (7701179566621,7701179566638) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (27642709/33554432:ℚ) (7355205854228,7355205854247) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (32885589/33554432:ℚ) (9685915254200,9685915254205) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (33409877/33554432:ℚ) (9931804719301,9931804719305) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw4,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw19.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1110111011000 : Fin 3 → ℚ := ![(43527439/8388608:ℚ), (-2721305/524288:ℚ), (-1373509/262144:ℚ)]

private def mixed_1110111011000 : ℚ := (52821/8192:ℚ)

private def form_1110111011000 : CornerBilinear := cornerBilinearOf 0 shift_1110111011000 mixed_1110111011000

private theorem check_1110111011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110111011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111011000) (cross:=mixed_1110111011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111011000) (ps:=profiles) box_1110111011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw22,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((13/16:ℚ):ℝ)≤x ∧ x≤((27/32:ℚ):ℝ)) (hy : ((13/16:ℚ):ℝ)≤y ∧ y≤((53/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_1110111011000.horizontal.Contains x := hx
  have hY : box_1110111011000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1110111011000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B1110111011000
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B111011101100100

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_111011101100100 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(53/64:ℚ),(107/128:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (28010027/33554432:ℚ) (7510715371751,7510715371768) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (27040213/33554432:ℚ) (7102740674959,7102740674978) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (33331669/33554432:ℚ) (9894981146418,9894981146421) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32807381/33554432:ℚ) (9649431214231,9649431214236) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (107/128:ℚ) (7527459094576,7527459094594) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (28141179/33554432:ℚ) (7566530979466,7566530979483) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (27171205/33554432:ℚ) (7157353433148,7157353433167) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (33462661/33554432:ℚ) (9956686140160,9956686140164) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (32676229/33554432:ℚ) (9588362933809,9588362933815) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1764575/2097152:ℚ) (7605784213362,7605784213379) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1708833/2097152:ℚ) (7228510737111,7228510737130) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2069281/2097152:ℚ) (9790179901157,9790179901162) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw11,pw12,pw13,pw13]⟩

private def pw14 := cornerPower qLo qHi (7091085/8388608:ℚ) (7661853792319,7661853792336) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (6868083/8388608:ℚ) (7283482614181,7283482614200) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (8309875/8388608:ℚ) (9851648994605,9851648994609) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (8244339/8388608:ℚ) (9728789327045,9728789327049) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw1,pw6,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (53/64:ℚ) (107/128:ℚ) pw21.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((53/64:ℚ):ℝ) ((107/128:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_111011101100100 : Fin 3 → ℚ := ![(14340441/16777216:ℚ), (37699/262144:ℚ), (-11/2048:ℚ)]

private def mixed_111011101100100 : ℚ := (3/512:ℚ)

private def form_111011101100100 : CornerBilinear := cornerBilinearOf 0 shift_111011101100100 mixed_111011101100100

private theorem check_111011101100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011101100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101100100) (cross:=mixed_111011101100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101100100) (ps:=profiles) box_111011101100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw23,pw24,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((13/16:ℚ):ℝ)≤x ∧ x≤((53/64:ℚ):ℝ)) (hy : ((53/64:ℚ):ℝ)≤y ∧ y≤((107/128:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_111011101100100.horizontal.Contains x := hx
  have hY : box_111011101100100.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_111011101100100 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B111011101100100
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B1110111011001011

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_1110111011001011 : RayRectangle := ⟨⟨(105/128:ℚ),(53/64:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (105/128:ℚ) (7305676926959,7305676926977) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (107/128:ℚ) (7527459094576,7527459094594) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (28252793/33554432:ℚ) (7614151640858,7614151640875) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (27321735/33554432:ℚ) (7220302344678,7220302344697) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (33351047/33554432:ℚ) (9904100408321,9904100408325) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32826759/33554432:ℚ) (9658466317281,9658466317286) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (14191969/16777216:ℚ) (7670246066621,7670246066637) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (13726367/16777216:ℚ) (7275249129659,7275249129678) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16741023/16777216:ℚ) (9965829645293,9965829645296) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16347807/16777216:ℚ) (9597380153967,9597380153973) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (7091085/8388608:ℚ) (7661853792319,7661853792336) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (6868083/8388608:ℚ) (7283482614181,7283482614200) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (8309875/8388608:ℚ) (9851648994605,9851648994609) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (8244339/8388608:ℚ) (9728789327045,9728789327049) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (14247739/16777216:ℚ) (7718074359732,7718074359749) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (13801669/16777216:ℚ) (7338608889249,7338608889268) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (16685253/16777216:ℚ) (9913260908179,9913260908183) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (16423109/16777216:ℚ) (9667542327082,9667542327088) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (128/105:ℚ) (10856799162930,10856799162956) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (105/128:ℚ) (53/64:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((105/128:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(105/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (128/107:ℚ) (10772110210983,10772110211007) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (107/128:ℚ) (27/32:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((107/128:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(107/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_1110111011001011 : Fin 3 → ℚ := ![(7174009/8388608:ℚ), (2347/16384:ℚ), (-101/16384:ℚ)]

private def mixed_1110111011001011 : ℚ := (7/1024:ℚ)

private def form_1110111011001011 : CornerBilinear := cornerBilinearOf 0 shift_1110111011001011 mixed_1110111011001011

private theorem check_1110111011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110111011001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111011001011) (cross:=mixed_1110111011001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111011001011) (ps:=profiles) box_1110111011001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((105/128:ℚ):ℝ)≤x ∧ x≤((53/64:ℚ):ℝ)) (hy : ((107/128:ℚ):ℝ)≤y ∧ y≤((27/32:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_1110111011001011.horizontal.Contains x := hx
  have hY : box_1110111011001011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1110111011001011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B1110111011001011
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B11101110110011

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_11101110110011 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(53/64:ℚ),(27/32:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1764575/2097152:ℚ) (7605784213362,7605784213379) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1708833/2097152:ℚ) (7228510737111,7228510737130) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (2069281/2097152:ℚ) (9790179901157,9790179901162) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw3,pw3]⟩

private def pw4 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (14247739/16777216:ℚ) (7718074359732,7718074359749) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13801669/16777216:ℚ) (7338608889249,7338608889268) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (16685253/16777216:ℚ) (9913260908179,9913260908183) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16423109/16777216:ℚ) (9667542327082,9667542327088) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw4,![pw5,pw6,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (28456107/33554432:ℚ) (7701179566621,7701179566638) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (27642709/33554432:ℚ) (7355205854228,7355205854247) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (32885589/33554432:ℚ) (9685915254200,9685915254205) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (33409877/33554432:ℚ) (9931804719301,9931804719305) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw4,pw0,![pw9,pw10,pw11,pw12]⟩

private def pw13 := cornerPower qLo qHi (28718361/33554432:ℚ) (7813974728944,7813974728959) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (27904743/33554432:ℚ) (7466019112276,7466019112294) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (33147623/33554432:ℚ) (9808524018693,9808524018697) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw4,pw4,![pw13,pw14,pw15,pw15]⟩

private def pw16 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (53/64:ℚ) (27/32:ℚ) pw17.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((53/64:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_11101110110011 : Fin 3 → ℚ := ![(14326237/16777216:ℚ), (37965/262144:ℚ), (-703/131072:ℚ)]

private def mixed_11101110110011 : ℚ := (3/512:ℚ)

private def form_11101110110011 : CornerBilinear := cornerBilinearOf 0 shift_11101110110011 mixed_11101110110011

private theorem check_11101110110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101110110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110110011) (cross:=mixed_11101110110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110110011) (ps:=profiles) box_11101110110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((53/64:ℚ):ℝ)≤x ∧ x≤((27/32:ℚ):ℝ)) (hy : ((53/64:ℚ):ℝ)≤y ∧ y≤((27/32:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_11101110110011.horizontal.Contains x := hx
  have hY : box_11101110110011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11101110110011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B11101110110011
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B111011101101

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_111011101101 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(13/16:ℚ),(27/32:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (28246621/33554432:ℚ) (7611515447312,7611515447329) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (27327907/33554432:ℚ) (7222887702805,7222887702824) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (32570787/33554432:ℚ) (9539369836513,9539369836519) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33619363/33554432:ℚ) (10030687877907,10030687877910) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (28718361/33554432:ℚ) (7813974728944,7813974728959) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (27904743/33554432:ℚ) (7466019112276,7466019112294) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33147623/33554432:ℚ) (9808524018693,9808524018697) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw6,pw7,pw8,pw8]⟩

private def pw9 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14346595/16777216:ℚ) (7803122462387,7803122462403) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13964957/16777216:ℚ) (7476696009962,7476696009980) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16062109/16777216:ℚ) (9332902865635,9332902865642) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (17110685/16777216:ℚ) (10316858341872,10316858341878) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw1,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (29207835/33554432:ℚ) (8026111285879,8026111285894) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (28463845/33554432:ℚ) (7704499000483,7704499000499) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (32658149/33554432:ℚ) (9579955573556,9579955573562) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (33706725/33554432:ℚ) (10072031890958,10072031890962) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw0,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw20.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_111011101101 : Fin 3 → ℚ := ![(-269783/262144:ℚ), (1193249/524288:ℚ), (1210983/524288:ℚ)]

private def mixed_111011101101 : ℚ := (-42905/16384:ℚ)

private def form_111011101101 : CornerBilinear := cornerBilinearOf 0 shift_111011101101 mixed_111011101101

private theorem check_111011101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101101) (cross:=mixed_111011101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101101) (ps:=profiles) box_111011101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw21,pw22,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((27/32:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) (hy : ((13/16:ℚ):ℝ)≤y ∧ y≤((27/32:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_111011101101.horizontal.Contains x := hx
  have hY : box_111011101101.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_111011101101 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B111011101101
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B111011101110010

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_111011101110010 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14247739/16777216:ℚ) (7718074359732,7718074359749) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (13801669/16777216:ℚ) (7338608889249,7338608889268) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (16685253/16777216:ℚ) (9913260908179,9913260908183) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16423109/16777216:ℚ) (9667542327082,9667542327088) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (109/128:ℚ) (7751679607929,7751679607945) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (3578327/4194304:ℚ) (7774446479136,7774446479152) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3466793/4194304:ℚ) (7393888421348,7393888421366) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4187689/4194304:ℚ) (9975014473087,9975014473091) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4089385/4194304:ℚ) (9606438200003,9606438200009) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (28718361/33554432:ℚ) (7813974728944,7813974728959) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (27904743/33554432:ℚ) (7466019112276,7466019112294) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33147623/33554432:ℚ) (9808524018693,9808524018697) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw11,pw12,pw13,pw13]⟩

private def pw14 := cornerPower qLo qHi (28849487/33554432:ℚ) (7870598577332,7870598577348) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (28035761/33554432:ℚ) (7521655205843,7521655205860) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (33278641/33554432:ℚ) (9870042092459,9870042092463) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (33016497/33554432:ℚ) (9747097482375,9747097482379) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw1,pw6,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (53/64:ℚ) (27/32:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((53/64:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (109/128:ℚ) pw21.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((109/128:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_111011101110010 : Fin 3 → ℚ := ![(14326129/16777216:ℚ), (37965/262144:ℚ), (-351/65536:ℚ)]

private def mixed_111011101110010 : ℚ := (3/512:ℚ)

private def form_111011101110010 : CornerBilinear := cornerBilinearOf 0 shift_111011101110010 mixed_111011101110010

private theorem check_111011101110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101110010) (cross:=mixed_111011101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101110010) (ps:=profiles) box_111011101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw21,pw23,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((53/64:ℚ):ℝ)≤x ∧ x≤((27/32:ℚ):ℝ)) (hy : ((27/32:ℚ):ℝ)≤y ∧ y≤((109/128:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_111011101110010.horizontal.Contains x := hx
  have hY : box_111011101110010.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_111011101110010 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B111011101110010
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B1110111011100111

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_1110111011100111 : RayRectangle := ⟨⟨(107/128:ℚ),(27/32:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (107/128:ℚ) (7527459094576,7527459094594) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (109/128:ℚ) (7751679607929,7751679607945) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (7184521/8388608:ℚ) (7822482024813,7822482024829) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (6971255/8388608:ℚ) (7457657053055,7457657053073) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (8347511/8388608:ℚ) (9922461742265,9922461742268) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8216439/8388608:ℚ) (9676658348832,9676658348837) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (902163/1048576:ℚ) (7879131161502,7879131161518) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (875501/1048576:ℚ) (7513267644071,7513267644088) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1047533/1048576:ℚ) (9984239245530,9984239245533) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1022957/1048576:ℚ) (9615535713797,9615535713803) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (28849487/33554432:ℚ) (7870598577332,7870598577348) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (28035761/33554432:ℚ) (7521655205843,7521655205860) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (33278641/33554432:ℚ) (9870042092459,9870042092463) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (33016497/33554432:ℚ) (9747097482375,9747097482379) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (28980613/33554432:ℚ) (7927373175490,7927373175505) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (28166779/33554432:ℚ) (7577443598789,7577443598807) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (33409659/33554432:ℚ) (9931702005701,9931702005705) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (32885371/33554432:ℚ) (9685813486564,9685813486569) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (128/107:ℚ) (10772110210983,10772110211007) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (107/128:ℚ) (27/32:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((107/128:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(107/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (128/109:ℚ) (10689632076114,10689632076136) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (109/128:ℚ) (55/64:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((109/128:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(109/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_1110111011100111 : Fin 3 → ℚ := ![(14322619/16777216:ℚ), (19015/131072:ℚ), (-351/65536:ℚ)]

private def mixed_1110111011100111 : ℚ := (3/512:ℚ)

private def form_1110111011100111 : CornerBilinear := cornerBilinearOf 0 shift_1110111011100111 mixed_1110111011100111

private theorem check_1110111011100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110111011100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111011100111) (cross:=mixed_1110111011100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111011100111) (ps:=profiles) box_1110111011100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((107/128:ℚ):ℝ)≤x ∧ x≤((27/32:ℚ):ℝ)) (hy : ((109/128:ℚ):ℝ)≤y ∧ y≤((55/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_1110111011100111.horizontal.Contains x := hx
  have hY : box_1110111011100111.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1110111011100111 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B1110111011100111
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B1110111011110

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_1110111011110 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(27/32:ℚ),(55/64:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (28718361/33554432:ℚ) (7813974728944,7813974728959) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (27904743/33554432:ℚ) (7466019112276,7466019112294) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (33147623/33554432:ℚ) (9808524018693,9808524018697) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw3,pw3]⟩

private def pw4 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (28980613/33554432:ℚ) (7927373175490,7927373175505) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (28166779/33554432:ℚ) (7577443598789,7577443598807) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33409659/33554432:ℚ) (9931702005701,9931702005705) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32885371/33554432:ℚ) (9685813486564,9685813486569) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw4,![pw5,pw6,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (29207835/33554432:ℚ) (8026111285879,8026111285894) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28463845/33554432:ℚ) (7704499000483,7704499000499) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (32658149/33554432:ℚ) (9579955573556,9579955573562) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33706725/33554432:ℚ) (10072031890958,10072031890962) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw0,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (14723523/16777216:ℚ) (8130545750678,8130545750692) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (14374461/16777216:ℚ) (7827158329512,7827158329528) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (16471613/16777216:ℚ) (9712835431483,9712835431488) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (16733757/16777216:ℚ) (9958974909608,9958974909611) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw4,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw19.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1110111011110 : Fin 3 → ℚ := ![(49030039/16777216:ℚ), (-151175/65536:ℚ), (-622215/262144:ℚ)]

private def mixed_1110111011110 : ℚ := (23041/8192:ℚ)

private def form_1110111011110 : CornerBilinear := cornerBilinearOf 0 shift_1110111011110 mixed_1110111011110

private theorem check_1110111011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110111011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111011110) (cross:=mixed_1110111011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111011110) (ps:=profiles) box_1110111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw22,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((27/32:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) (hy : ((27/32:ℚ):ℝ)≤y ∧ y≤((55/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_1110111011110.horizontal.Contains x := hx
  have hY : box_1110111011110.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1110111011110 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B1110111011110
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B111011101111100

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_111011101111100 : RayRectangle := ⟨⟨(27/32:ℚ),(55/64:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (28980613/33554432:ℚ) (7927373175490,7927373175505) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (28166779/33554432:ℚ) (7577443598789,7577443598807) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (33409659/33554432:ℚ) (9931702005701,9931702005705) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32885371/33554432:ℚ) (9685813486564,9685813486569) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (111/128:ℚ) (7978319795984,7978319795999) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (14555869/16777216:ℚ) (7984297805252,7984297805267) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14148899/16777216:ℚ) (7633384424239,7633384424256) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16770339/16777216:ℚ) (9993503999539,9993503999542) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16377123/16777216:ℚ) (9624672732613,9624672732619) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (29203211/33554432:ℚ) (8024097457220,8024097457235) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (28468469/33554432:ℚ) (7706482848001,7706482848017) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33187061/33554432:ℚ) (9827026766103,9827026766107) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw11,pw12,pw13,pw13]⟩

private def pw14 := cornerPower qLo qHi (14667163/16777216:ℚ) (8081272504566,8081272504580) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (14299749/16777216:ℚ) (7762776884984,7762776885000) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (16659045/16777216:ℚ) (9888592734127,9888592734131) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (16527973/16777216:ℚ) (9765562555218,9765562555223) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw1,pw6,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (111/128:ℚ) pw21.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((111/128:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_111011101111100 : Fin 3 → ℚ := ![(14300045/16777216:ℚ), (19223/131072:ℚ), (-593/131072:ℚ)]

private def mixed_111011101111100 : ℚ := (5/1024:ℚ)

private def form_111011101111100 : CornerBilinear := cornerBilinearOf 0 shift_111011101111100 mixed_111011101111100

private theorem check_111011101111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101111100) (cross:=mixed_111011101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101111100) (ps:=profiles) box_111011101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw22,pw23,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((27/32:ℚ):ℝ)≤x ∧ x≤((55/64:ℚ):ℝ)) (hy : ((55/64:ℚ):ℝ)≤y ∧ y≤((111/128:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_111011101111100.horizontal.Contains x := hx
  have hY : box_111011101111100.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_111011101111100 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B111011101111100
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B11101110111110110

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_11101110111110110 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(111/128:ℚ),(223/256:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (109/128:ℚ) (7751679607929,7751679607945) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (111/128:ℚ) (7978319795984,7978319795999) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (3652883/4194304:ℚ) (8032745086412,8032745086427) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (3556077/4194304:ℚ) (7697966593353,7697966593370) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4178669/4194304:ℚ) (9940982206424,9940982206427) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4113133/4194304:ℚ) (9695008244106,9695008244111) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (223/256:ℚ) (8035355775031,8035355775046) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (1830539/2097152:ℚ) (8061326319270,8061326319285) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1782133/2097152:ℚ) (7726082173407,7726082173423) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2093429/2097152:ℚ) (9971877332938,9971877332941) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2052469/2097152:ℚ) (9664410447368,9664410447374) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (14667163/16777216:ℚ) (8081272504566,8081272504580) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (14299749/16777216:ℚ) (7762776884984,7762776885000) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (16659045/16777216:ℚ) (9888592734127,9888592734131) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (16527973/16777216:ℚ) (9765562555218,9765562555223) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (7349971/8388608:ℚ) (8109916396246,8109916396261) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (7166253/8388608:ℚ) (7790980357844,7790980357860) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (8345901/8388608:ℚ) (9919428669704,9919428669708) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (8247597/8388608:ℚ) (9734883618505,9734883618510) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (128/109:ℚ) (10689632076114,10689632076136) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (109/128:ℚ) (55/64:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((109/128:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(109/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (128/111:ℚ) (10609268041344,10609268041364) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (111/128:ℚ) (223/256:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((111/128:ℚ):ℝ) ((223/256:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(111/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw24 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_11101110111110110 : Fin 3 → ℚ := ![(7142213/8388608:ℚ), (9683/65536:ℚ), (-121/32768:ℚ)]

private def mixed_11101110111110110 : ℚ := (1/256:ℚ)

private def form_11101110111110110 : CornerBilinear := cornerBilinearOf 0 shift_11101110111110110 mixed_11101110111110110

private theorem check_11101110111110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101110111110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110111110110) (cross:=mixed_11101110111110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110111110110) (ps:=profiles) box_11101110111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw25,pw26,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((109/128:ℚ):ℝ)≤x ∧ x≤((55/64:ℚ):ℝ)) (hy : ((111/128:ℚ):ℝ)≤y ∧ y≤((223/256:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_11101110111110110.horizontal.Contains x := hx
  have hY : box_11101110111110110.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11101110111110110 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B11101110111110110
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamCompressedSlab1Packet2C0B11101110111111

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)],![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)],![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)],![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)],![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)]⟩,
  ⟨![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)],![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)]⟩,
  ⟨![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)],![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)],![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)]⟩,
  ⟨![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)],![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]⟩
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

private def box_11101110111111 : RayRectangle := ⟨⟨(55/64:ℚ),(7/8:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (29203211/33554432:ℚ) (8024097457220,8024097457235) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (28468469/33554432:ℚ) (7706482848001,7706482848017) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (33187061/33554432:ℚ) (9827026766103,9827026766107) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw3,pw3]⟩

private def pw4 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (29465441/33554432:ℚ) (8138597237409,8138597237423) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (28730527/33554432:ℚ) (7819221993488,7819221993504) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (33449119/33554432:ℚ) (9950300495708,9950300495712) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32924831/33554432:ℚ) (9704240790314,9704240790319) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw4,![pw5,pw6,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (14723523/16777216:ℚ) (8130545750678,8130545750692) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14374461/16777216:ℚ) (7827158329512,7827158329528) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (16471613/16777216:ℚ) (9712835431483,9712835431488) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16733757/16777216:ℚ) (9958974909608,9958974909611) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw4,pw0,![pw9,pw10,pw11,pw12]⟩

private def pw13 := cornerPower qLo qHi (14843881/16777216:ℚ) (8236139414650,8236139414664) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (14516247/16777216:ℚ) (7949878037050,7949878037065) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (16613399/16777216:ℚ) (9845682805672,9845682805676) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw4,pw4,![pw13,pw14,pw15,pw15]⟩

private def pw16 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (7/8:ℚ) pw17.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_11101110111111 : Fin 3 → ℚ := ![(40243715/8388608:ℚ), (-1164961/262144:ℚ), (-295839/65536:ℚ)]

private def mixed_11101110111111 : ℚ := (10757/2048:ℚ)

private def form_11101110111111 : CornerBilinear := cornerBilinearOf 0 shift_11101110111111 mixed_11101110111111

private theorem check_11101110111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101110111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110111111) (cross:=mixed_11101110111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110111111) (ps:=profiles) box_11101110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/2:ℚ), (21/50:ℚ), (2/25:ℚ), (0:ℚ)], ![(1/2:ℚ), (1029/2500:ℚ), (49/625:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (1071/2500:ℚ), (51/625:ℚ), (0:ℚ)], ![(49/100:ℚ), (21/50:ℚ), (2/25:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (41/100:ℚ), (9/100:ℚ), (0:ℚ)], ![(1/2:ℚ), (2009/5000:ℚ), (441/5000:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (2091/5000:ℚ), (459/5000:ℚ), (0:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (9/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2/25:ℚ), (21/50:ℚ), (1/2:ℚ)], ![(221/2500:ℚ), (527/1250:ℚ), (49/100:ℚ)], ![(51/625:ℚ), (1071/2500:ℚ), (49/100:ℚ)], ![(2801/31250:ℚ), (107017/250000:ℚ), (4823/10000:ℚ)], ![(9/100:ℚ), (41/100:ℚ), (1/2:ℚ)], ![(491/5000:ℚ), (2059/5000:ℚ), (49/100:ℚ)], ![(459/5000:ℚ), (2091/5000:ℚ), (49/100:ℚ)], ![(49793/500000:ℚ), (209057/500000:ℚ), (4823/10000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((55/64:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) (hy : ((55/64:ℚ):ℝ)≤y ∧ y≤((7/8:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_11101110111111.horizontal.Contains x := hx
  have hY : box_11101110111111.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11101110111111 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamCompressedSlab1Packet2C0B11101110111111
end

section
open HlawkaSchatten.Threshold
namespace HlawkaSeamCompressedSlab1Packet2C0

private def config : SeamCornerConfig :=
  ⟨(23:ℚ), (780239/492276:ℚ), (301994/190537:ℚ),
    (1/8:ℚ), (4/3:ℚ), (16352500871850,16352500872000)⟩

private def p_1110111011000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011000 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(13/16:ℚ),(53/64:ℚ)⟩⟩
private theorem cover_1110111011000 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011000 0 r_1110111011000 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B1110111011000.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B1110111011000.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B1110111011000.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101100100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101100100 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(53/64:ℚ),(107/128:ℚ)⟩⟩
private theorem cover_111011101100100 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101100100 0 r_111011101100100 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B111011101100100.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B111011101100100.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B111011101100100.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101100101000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/400:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101100101000 : RayRectangle := ⟨⟨(13/16:ℚ),(105/128:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_111011101100101000 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101100101000 0 r_111011101100101000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_111011101100101000 0).Contains t := hp 0
  have hd : (p_111011101100101000 1).Contains d := hp 1
  have he : (p_111011101100101000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_111011101100101000,r_111011101100101000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (105/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (107/128:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/400:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (22533/40000:ℝ) (-207/20000:ℝ) (-943/20000:ℝ) (23/400:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(105/128:ℝ)) (cLo:=(107/128:ℝ)) (cHi:=(27/32:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_111011101100101001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101100101001 : RayRectangle := ⟨⟨(13/16:ℚ),(105/128:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private def data_111011101100101001 : SeamCornerTree := .parameter 2 (.leaf (.smooth ⟨(6095213069/10000000000000:ℚ),⟨(-143607025831/10000000000000:ℚ),(-18943646201/5000000000000:ℚ)⟩,(13/16:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7250614611919,7250614611938),
    (8856253776909,8856253776931),
    (8905968063341,8905968063362)⟩,⟨(7583286365720,7583286365737),
    (9004810879494,9004810879514),
    (9053944576526,9053944576545)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩]⟩ ⟨(13/32:ℚ),(1/2:ℚ),(14533339531334,14533339531476)⟩)) (.leaf (.direct ⟨(8019485/8388608:ℚ),(76931/524288:ℚ),(1611/524288:ℚ)⟩ ![⟨(7730970807126,7730970807142),
    (9071274822771,9071274822790),
    (9116499226461,9116499226480)⟩,⟨(7106406785539,7106406785558),
    (8842361440003,8842361440026),
    (8788641499451,8788641499475)⟩,⟨(9837513987557,9837513987561),
    (9961004881288,9961004881291),
    (9918404955843,9918404955848)⟩,⟨(9470843487924,9470843487930),
    (9826167129197,9826167129203),
    (9776481828675,9776481828682)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7250614611919,7250614611938),
    (8856253776909,8856253776931),
    (8905968063341,8905968063362)⟩,⟨(7583286365720,7583286365737),
    (9004810879494,9004810879514),
    (9053944576526,9053944576545)⟩]))
private theorem cover_111011101100101001 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101100101001 0 r_111011101100101001 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_111011101100101001) (p:=p_111011101100101001) (r:=r_111011101100101001) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_111011101100101001.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_11101110110010100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110110010100 : RayRectangle := ⟨⟨(13/16:ℚ),(105/128:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_11101110110010100 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110110010100 0 r_11101110110010100 :=
  seam_chart_parameter_half_eq (p:=p_11101110110010100) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_111011101100101000 cover_111011101100101001

private def p_11101110110010101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110110010101 : RayRectangle := ⟨⟨(13/16:ℚ),(105/128:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private def data_11101110110010101 : SeamCornerTree := .leaf (.direct ⟨(15819081/16777216:ℚ),(36237/262144:ℚ),(-6559/524288:ℚ)⟩ ![⟨(7825638136883,7825638136899),
    (9111993820470,9111993820489),
    (9157661138018,9157661138035)⟩,⟨(7015061517533,7015061517553),
    (8800159287390,8800159287414),
    (8746860911542,8746860911566)⟩,⟨(9734474388927,9734474388931),
    (9922430537141,9922430537145),
    (9879875960577,9879875960582)⟩,⟨(9369243130046,9369243130053),
    (9787381009737,9787381009744),
    (9737390572571,9737390572579)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7250614611919,7250614611938),
    (8856253776909,8856253776931),
    (8905968063341,8905968063362)⟩,⟨(7583286365720,7583286365737),
    (9004810879494,9004810879514),
    (9053944576526,9053944576545)⟩])
private theorem cover_11101110110010101 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110110010101 0 r_11101110110010101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110110010101) (p:=p_11101110110010101) (r:=r_11101110110010101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110110010101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011001010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011001010 : RayRectangle := ⟨⟨(13/16:ℚ),(105/128:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_1110111011001010 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011001010 0 r_1110111011001010 :=
  seam_chart_parameter_half_eq (p:=p_1110111011001010) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110110010100 cover_11101110110010101

private def p_1110111011001011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011001011 : RayRectangle := ⟨⟨(105/128:ℚ),(53/64:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_1110111011001011 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011001011 0 r_1110111011001011 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B1110111011001011.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B1110111011001011.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B1110111011001011.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101100101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101100101 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(107/128:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_111011101100101 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101100101 0 r_111011101100101 :=
  seam_corner_chart_half_eq (r:=r_111011101100101) false
  (by decide +kernel) (by decide +kernel) cover_1110111011001010 cover_1110111011001011

private def p_11101110110010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110110010 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(53/64:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_11101110110010 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110110010 0 r_11101110110010 :=
  seam_corner_chart_half_eq (r:=r_11101110110010) true
  (by decide +kernel) (by decide +kernel) cover_111011101100100 cover_111011101100101

private def p_11101110110011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110110011 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(53/64:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_11101110110011 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110110011 0 r_11101110110011 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B11101110110011.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B11101110110011.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B11101110110011.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_1110111011001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011001 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(53/64:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_1110111011001 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011001 0 r_1110111011001 :=
  seam_corner_chart_half_eq (r:=r_1110111011001) false
  (by decide +kernel) (by decide +kernel) cover_11101110110010 cover_11101110110011

private def p_111011101100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101100 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(13/16:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_111011101100 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101100 0 r_111011101100 :=
  seam_corner_chart_half_eq (r:=r_111011101100) true
  (by decide +kernel) (by decide +kernel) cover_1110111011000 cover_1110111011001

private def p_111011101101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101101 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(13/16:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_111011101101 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101101 0 r_111011101101 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B111011101101.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B111011101101.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B111011101101.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_11101110110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110110 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(13/16:ℚ),(27/32:ℚ)⟩⟩
private theorem cover_11101110110 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110110 0 r_11101110110 :=
  seam_corner_chart_half_eq (r:=r_11101110110) false
  (by decide +kernel) (by decide +kernel) cover_111011101100 cover_111011101101

private def p_11101110111000000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/400:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000000 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_11101110111000000 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000000 0 r_11101110111000000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111000000 0).Contains t := hp 0
  have hd : (p_11101110111000000 1).Contains d := hp 1
  have he : (p_11101110111000000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111000000,r_11101110111000000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (27/32:ℝ) (109/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/400:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (22533/40000:ℝ) (-207/20000:ℝ) (-943/20000:ℝ) (23/400:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(27/32:ℝ)) (cHi:=(109/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111000001000 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111000001000 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_11101110111000001000 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001000 0 r_11101110111000001000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111000001000 0).Contains t := hp 0
  have hd : (p_11101110111000001000 1).Contains d := hp 1
  have he : (p_11101110111000001000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111000001000,r_11101110111000001000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (27/32:ℝ) (109/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(17/100:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-1173/80000:ℝ) (-5727/80000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(27/32:ℝ)) (cHi:=(109/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111000001001 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111000001001 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private def data_11101110111000001001 : SeamCornerTree := .leaf (.smooth ⟨(2897506731/10000000000000:ℚ),⟨(-13436572383/1000000000000:ℚ),(-36214715087/10000000000000:ℚ)⟩,(13/16:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(13/32:ℚ),(1/2:ℚ),(14533339531334,14533339531476)⟩)
private theorem cover_11101110111000001001 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001001 0 r_11101110111000001001 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111000001001) (p:=p_11101110111000001001) (r:=r_11101110111000001001) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111000001001.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011100000100 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_1110111011100000100 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_1110111011100000100 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100000100 0 r_1110111011100000100 :=
  seam_chart_parameter_half_eq (p:=p_1110111011100000100) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111000001000 cover_11101110111000001001

private def p_11101110111000001010 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111000001010 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_11101110111000001010 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001010 0 r_11101110111000001010 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111000001010 0).Contains t := hp 0
  have hd : (p_11101110111000001010 1).Contains d := hp 1
  have he : (p_11101110111000001010 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111000001010,r_11101110111000001010,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (27/32:ℝ) (109/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(17/100:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-621/40000:ℝ) (-2829/40000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(27/32:ℝ)) (cHi:=(109/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111000001011 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111000001011 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private def data_11101110111000001011 : SeamCornerTree := .leaf (.smooth ⟨(5869866119/10000000000000:ℚ),⟨(-139588292697/10000000000000:ℚ),(-20988168343/5000000000000:ℚ)⟩,(13/16:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(13/32:ℚ),(1/2:ℚ),(14533339531334,14533339531476)⟩)
private theorem cover_11101110111000001011 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001011 0 r_11101110111000001011 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111000001011) (p:=p_11101110111000001011) (r:=r_11101110111000001011) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111000001011.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011100000101 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_1110111011100000101 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_1110111011100000101 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100000101 0 r_1110111011100000101 :=
  seam_chart_parameter_half_eq (p:=p_1110111011100000101) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111000001010 cover_11101110111000001011

private def p_111011101110000010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_111011101110000010 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_111011101110000010 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110000010 0 r_111011101110000010 :=
  seam_chart_parameter_half_eq (p:=p_111011101110000010) 0
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011100000100 cover_1110111011100000101

private def p_11101110111000001100 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000001100 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_11101110111000001100 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001100 0 r_11101110111000001100 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111000001100 0).Contains t := hp 0
  have hd : (p_11101110111000001100 1).Contains d := hp 1
  have he : (p_11101110111000001100 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111000001100,r_11101110111000001100,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (27/32:ℝ) (109/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(17/100:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-1173/80000:ℝ) (-5727/80000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(27/32:ℝ)) (cHi:=(109/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111000001101 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000001101 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private def data_11101110111000001101 : SeamCornerTree := .leaf (.smooth ⟨(2897506731/10000000000000:ℚ),⟨(-138241961191/10000000000000:ℚ),(-3986650819/1000000000000:ℚ)⟩,(13/16:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(13/32:ℚ),(1/2:ℚ),(14533339531334,14533339531476)⟩)
private theorem cover_11101110111000001101 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001101 0 r_11101110111000001101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111000001101) (p:=p_11101110111000001101) (r:=r_11101110111000001101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111000001101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011100000110 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100000110 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_1110111011100000110 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100000110 0 r_1110111011100000110 :=
  seam_chart_parameter_half_eq (p:=p_1110111011100000110) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111000001100 cover_11101110111000001101

private def p_11101110111000001110 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000001110 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_11101110111000001110 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001110 0 r_11101110111000001110 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111000001110 0).Contains t := hp 0
  have hd : (p_11101110111000001110 1).Contains d := hp 1
  have he : (p_11101110111000001110 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111000001110,r_11101110111000001110,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (27/32:ℝ) (109/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(17/100:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-621/40000:ℝ) (-2829/40000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(27/32:ℝ)) (cHi:=(109/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111000001111 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000001111 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private def data_11101110111000001111 : SeamCornerTree := .leaf (.smooth ⟨(5869866119/10000000000000:ℚ),⟨(-14341230437/1000000000000:ℚ),(-22785471239/5000000000000:ℚ)⟩,(13/16:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(13/32:ℚ),(1/2:ℚ),(14533339531334,14533339531476)⟩)
private theorem cover_11101110111000001111 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001111 0 r_11101110111000001111 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111000001111) (p:=p_11101110111000001111) (r:=r_11101110111000001111) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111000001111.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011100000111 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100000111 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_1110111011100000111 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100000111 0 r_1110111011100000111 :=
  seam_chart_parameter_half_eq (p:=p_1110111011100000111) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111000001110 cover_11101110111000001111

private def p_111011101110000011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_111011101110000011 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_111011101110000011 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110000011 0 r_111011101110000011 :=
  seam_chart_parameter_half_eq (p:=p_111011101110000011) 0
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011100000110 cover_1110111011100000111

private def p_11101110111000001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000001 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_11101110111000001 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000001 0 r_11101110111000001 :=
  seam_chart_parameter_half_eq (p:=p_11101110111000001) 2
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_111011101110000010 cover_111011101110000011

private def p_1110111011100000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100000 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_1110111011100000 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100000 0 r_1110111011100000 :=
  seam_chart_parameter_half_eq (p:=p_1110111011100000) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111000000 cover_11101110111000001

private def p_1110111011100001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100001 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private def data_1110111011100001 : SeamCornerTree := .parameter 1 (.parameter 2 (.leaf (.smooth ⟨(197409897/100000000000:ℚ),⟨(-185081900903/10000000000000:ℚ),(-58892393821/10000000000000:ℚ)⟩,(13/16:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(13/32:ℚ),(1/2:ℚ),(14533339531334,14533339531476)⟩)) (.leaf (.direct ⟨(987819/1048576:ℚ),(146527/1048576:ℚ),(-2817/524288:ℚ)⟩ ![⟨(7916697889225,7916697889241),
    (9140783892698,9140783892716),
    (9207000357383,9207000357400)⟩,⟨(7090898561819,7090898561838),
    (8849288604812,8849288604835),
    (8767427302911,8767427302935)⟩,⟨(9758598899662,9758598899666),
    (9941403546765,9941403546769),
    (9878963683698,9878963683703)⟩,⟨(9332603560644,9332603560651),
    (9786462623747,9786462623754),
    (9710033179407,9710033179415)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩]))) (.leaf (.direct ⟨(15582585/16777216:ℚ),(34955/262144:ℚ),(-19393/1048576:ℚ)⟩ ![⟨(8013339874946,8013339874961),
    (9181748704509,9181748704527),
    (9248382618447,9248382618463)⟩,⟨(6998538200624,6998538200644),
    (8806585361949,8806585361972),
    (8725092683886,8725092683910)⟩,⟨(9654639842004,9654639842009),
    (9902391076304,9902391076309),
    (9839783435498,9839783435504)⟩,⟨(9230348806693,9230348806701),
    (9747019078961,9747019078969),
    (9670361138434,9670361138443)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7305676926959,7305676926977),
    (8856253776909,8856253776931),
    (8955486226506,8955486226527)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩]))
private theorem cover_1110111011100001 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100001 0 r_1110111011100001 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_1110111011100001) (p:=p_1110111011100001) (r:=r_1110111011100001) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_1110111011100001.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_111011101110000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110000 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_111011101110000 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110000 0 r_111011101110000 :=
  seam_chart_parameter_half_eq (p:=p_111011101110000) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011100000 cover_1110111011100001

private def p_111011101110001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110001 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_111011101110001 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110001 0 r_111011101110001 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_111011101110001 0).Contains t := hp 0
  have hd : (p_111011101110001 1).Contains d := hp 1
  have he : (p_111011101110001 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_111011101110001,r_111011101110001,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (109/128:ℝ) (55/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/100:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (5133/10000:ℝ) (-207/5000:ℝ) (-943/5000:ℝ) (23/100:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(109/128:ℝ)) (cHi:=(55/64:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111000 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(27/32:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_11101110111000 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111000 0 r_11101110111000 :=
  seam_corner_chart_half_eq (r:=r_11101110111000) true
  (by decide +kernel) (by decide +kernel) cover_111011101110000 cover_111011101110001

private def p_111011101110010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110010 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(27/32:ℚ),(109/128:ℚ)⟩⟩
private theorem cover_111011101110010 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110010 0 r_111011101110010 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B111011101110010.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B111011101110010.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B111011101110010.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101110011000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/400:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110011000 : RayRectangle := ⟨⟨(53/64:ℚ),(107/128:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_111011101110011000 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110011000 0 r_111011101110011000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_111011101110011000 0).Contains t := hp 0
  have hd : (p_111011101110011000 1).Contains d := hp 1
  have he : (p_111011101110011000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_111011101110011000,r_111011101110011000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (107/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (109/128:ℝ) (55/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/400:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (22533/40000:ℝ) (-207/20000:ℝ) (-943/20000:ℝ) (23/400:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(107/128:ℝ)) (cLo:=(109/128:ℝ)) (cHi:=(55/64:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_111011101110011001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110011001 : RayRectangle := ⟨⟨(53/64:ℚ),(107/128:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private def data_111011101110011001 : SeamCornerTree := .leaf (.smooth ⟨(3660101909/10000000000000:ℚ),⟨(-1087541313/78125000000:ℚ),(-6233068123/2000000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7471784217598,7471784217616),
    (8955486226506,8955486226527),
    (9004810879494,9004810879514)⟩,⟨(7808113529097,7808113529113),
    (9102889814816,9102889814834),
    (9151649036351,9151649036368)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)
private theorem cover_111011101110011001 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110011001 0 r_111011101110011001 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_111011101110011001) (p:=p_111011101110011001) (r:=r_111011101110011001) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_111011101110011001.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_11101110111001100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111001100 : RayRectangle := ⟨⟨(53/64:ℚ),(107/128:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_11101110111001100 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111001100 0 r_11101110111001100 :=
  seam_chart_parameter_half_eq (p:=p_11101110111001100) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_111011101110011000 cover_111011101110011001

private def p_11101110111001101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111001101 : RayRectangle := ⟨⟨(53/64:ℚ),(107/128:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private def data_11101110111001101 : SeamCornerTree := .leaf (.direct ⟨(15849667/16777216:ℚ),(146121/1048576:ℚ),(-13011/1048576:ℚ)⟩ ![⟨(8039733040668,8039733040683),
    (9203620748161,9203620748178),
    (9248936902601,9248936902617)⟩,⟨(7246401131696,7246401131715),
    (8905641451434,8905641451456),
    (8852763646190,8852763646213)⟩,⟨(9748782951780,9748782951784),
    (9927779508186,9927779508190),
    (9885264681127,9885264681132)⟩,⟨(9383351257426,9383351257433),
    (9792805796260,9792805796267),
    (9742811431749,9742811431757)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7471784217598,7471784217616),
    (8955486226506,8955486226527),
    (9004810879494,9004810879514)⟩,⟨(7808113529097,7808113529113),
    (9102889814816,9102889814834),
    (9151649036351,9151649036368)⟩])
private theorem cover_11101110111001101 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111001101 0 r_11101110111001101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111001101) (p:=p_11101110111001101) (r:=r_11101110111001101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111001101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011100110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100110 : RayRectangle := ⟨⟨(53/64:ℚ),(107/128:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_1110111011100110 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100110 0 r_1110111011100110 :=
  seam_chart_parameter_half_eq (p:=p_1110111011100110) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111001100 cover_11101110111001101

private def p_1110111011100111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100111 : RayRectangle := ⟨⟨(107/128:ℚ),(27/32:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_1110111011100111 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100111 0 r_1110111011100111 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B1110111011100111.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B1110111011100111.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B1110111011100111.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101110011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110011 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(109/128:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_111011101110011 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110011 0 r_111011101110011 :=
  seam_corner_chart_half_eq (r:=r_111011101110011) false
  (by decide +kernel) (by decide +kernel) cover_1110111011100110 cover_1110111011100111

private def p_11101110111001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111001 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(27/32:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_11101110111001 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111001 0 r_11101110111001 :=
  seam_corner_chart_half_eq (r:=r_11101110111001) true
  (by decide +kernel) (by decide +kernel) cover_111011101110010 cover_111011101110011

private def p_1110111011100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011100 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(27/32:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_1110111011100 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011100 0 r_1110111011100 :=
  seam_corner_chart_half_eq (r:=r_1110111011100) false
  (by decide +kernel) (by decide +kernel) cover_11101110111000 cover_11101110111001

private def p_11101110111010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111010 : RayRectangle := ⟨⟨(13/16:ℚ),(53/64:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111010 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111010 0 r_11101110111010 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111010 0).Contains t := hp 0
  have hd : (p_11101110111010 1).Contains d := hp 1
  have he : (p_11101110111010 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111010,r_11101110111010,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (13/16:ℝ) (53/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (55/64:ℝ) (7/8:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/100:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (5133/10000:ℝ) (-207/5000:ℝ) (-943/5000:ℝ) (23/100:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(13/16:ℝ)) (bHi:=(53/64:ℝ)) (cLo:=(55/64:ℝ)) (cHi:=(7/8:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/400:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011000 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_11101110111011000 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011000 0 r_11101110111011000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111011000 0).Contains t := hp 0
  have hd : (p_11101110111011000 1).Contains d := hp 1
  have he : (p_11101110111011000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111011000,r_11101110111011000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (55/64:ℝ) (111/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/400:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (22533/40000:ℝ) (-207/20000:ℝ) (-943/20000:ℝ) (23/400:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(27/32:ℝ)) (cLo:=(55/64:ℝ)) (cHi:=(111/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011001000 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111011001000 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_11101110111011001000 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001000 0 r_11101110111011001000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111011001000 0).Contains t := hp 0
  have hd : (p_11101110111011001000 1).Contains d := hp 1
  have he : (p_11101110111011001000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111011001000,r_11101110111011001000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (55/64:ℝ) (111/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(17/100:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-1173/80000:ℝ) (-5727/80000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(27/32:ℝ)) (cLo:=(55/64:ℝ)) (cHi:=(111/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011001001 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111011001001 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private def data_11101110111011001001 : SeamCornerTree := .leaf (.smooth ⟨(680373649/10000000000000:ℚ),⟨(-63431115737/5000000000000:ℚ),(-29902524297/10000000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)
private theorem cover_11101110111011001001 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001001 0 r_11101110111011001001 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111011001001) (p:=p_11101110111011001001) (r:=r_11101110111011001001) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111011001001.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011101100100 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_1110111011101100100 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_1110111011101100100 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101100100 0 r_1110111011101100100 :=
  seam_chart_parameter_half_eq (p:=p_1110111011101100100) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111011001000 cover_11101110111011001001

private def p_11101110111011001010 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111011001010 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_11101110111011001010 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001010 0 r_11101110111011001010 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111011001010 0).Contains t := hp 0
  have hd : (p_11101110111011001010 1).Contains d := hp 1
  have he : (p_11101110111011001010 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111011001010,r_11101110111011001010,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (55/64:ℝ) (111/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(17/100:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-621/40000:ℝ) (-2829/40000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(27/32:ℝ)) (cLo:=(55/64:ℝ)) (cHi:=(111/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011001011 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_11101110111011001011 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private def data_11101110111011001011 : SeamCornerTree := .leaf (.smooth ⟨(849067621/2500000000000:ℚ),⟨(-131592508591/10000000000000:ℚ),(-35164262431/10000000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)
private theorem cover_11101110111011001011 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001011 0 r_11101110111011001011 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111011001011) (p:=p_11101110111011001011) (r:=r_11101110111011001011) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111011001011.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011101100101 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_1110111011101100101 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_1110111011101100101 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101100101 0 r_1110111011101100101 :=
  seam_chart_parameter_half_eq (p:=p_1110111011101100101) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111011001010 cover_11101110111011001011

private def p_111011101110110010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩]
private def r_111011101110110010 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_111011101110110010 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110110010 0 r_111011101110110010 :=
  seam_chart_parameter_half_eq (p:=p_111011101110110010) 0
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011101100100 cover_1110111011101100101

private def p_11101110111011001100 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011001100 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_11101110111011001100 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001100 0 r_11101110111011001100 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111011001100 0).Contains t := hp 0
  have hd : (p_11101110111011001100 1).Contains d := hp 1
  have he : (p_11101110111011001100 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111011001100,r_11101110111011001100,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (55/64:ℝ) (111/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(17/100:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-1173/80000:ℝ) (-5727/80000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(27/32:ℝ)) (cLo:=(55/64:ℝ)) (cHi:=(111/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011001101 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011001101 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private def data_11101110111011001101 : SeamCornerTree := .leaf (.smooth ⟨(680373649/10000000000000:ℚ),⟨(-130329866683/10000000000000:ℚ),(-33137541111/10000000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)
private theorem cover_11101110111011001101 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001101 0 r_11101110111011001101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111011001101) (p:=p_11101110111011001101) (r:=r_11101110111011001101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111011001101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011101100110 : SeamParameterBox := ![⟨(4/25:ℚ),(17/100:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_1110111011101100110 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_1110111011101100110 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101100110 0 r_1110111011101100110 :=
  seam_chart_parameter_half_eq (p:=p_1110111011101100110) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111011001100 cover_11101110111011001101

private def p_11101110111011001110 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(3/800:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011001110 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_11101110111011001110 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001110 0 r_11101110111011001110 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_11101110111011001110 0).Contains t := hp 0
  have hd : (p_11101110111011001110 1).Contains d := hp 1
  have he : (p_11101110111011001110 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_11101110111011001110,r_11101110111011001110,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (55/64:ℝ) (111/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(69/800:ℝ)) (tLo:=(17/100:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (44399/80000:ℝ) (-621/40000:ℝ) (-2829/40000:ℝ) (69/800:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(27/32:ℝ)) (cLo:=(55/64:ℝ)) (cHi:=(111/128:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011001111 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(3/800:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011001111 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private def data_11101110111011001111 : SeamCornerTree := .leaf (.smooth ⟨(849067621/2500000000000:ℚ),⟨(-135012841029/10000000000000:ℚ),(-9586763389/2500000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)
private theorem cover_11101110111011001111 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001111 0 r_11101110111011001111 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111011001111) (p:=p_11101110111011001111) (r:=r_11101110111011001111) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111011001111.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011101100111 : SeamParameterBox := ![⟨(17/100:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_1110111011101100111 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_1110111011101100111 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101100111 0 r_1110111011101100111 :=
  seam_chart_parameter_half_eq (p:=p_1110111011101100111) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111011001110 cover_11101110111011001111

private def p_111011101110110011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩]
private def r_111011101110110011 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_111011101110110011 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110110011 0 r_111011101110110011 :=
  seam_chart_parameter_half_eq (p:=p_111011101110110011) 0
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011101100110 cover_1110111011101100111

private def p_11101110111011001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011001 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_11101110111011001 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011001 0 r_11101110111011001 :=
  seam_chart_parameter_half_eq (p:=p_11101110111011001) 2
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_111011101110110010 cover_111011101110110011

private def p_1110111011101100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011101100 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_1110111011101100 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101100 0 r_1110111011101100 :=
  seam_chart_parameter_half_eq (p:=p_1110111011101100) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111011000 cover_11101110111011001

private def p_1110111011101101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011101101 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private def data_1110111011101101 : SeamCornerTree := .parameter 1 (.parameter 2 (.leaf (.smooth ⟨(296400283/200000000000:ℚ),⟨(-44383054391/2500000000000:ℚ),(-52806065621/10000000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)) (.parameter 0 (.leaf (.smooth ⟨(10746168897/10000000000000:ℚ),⟨(-17624592427/1000000000000:ℚ),(-14010270609/2500000000000:ℚ)⟩,(53/64:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩,⟨(9570091093206,9570091093212),
    (9908301040253,9908301040258),
    (9769611793167,9769611793174)⟩]⟩ ⟨(53/128:ℚ),(1/2:ℚ),(14418896062798,14418896062936)⟩)) (.leaf (.direct ⟨(15810879/16777216:ℚ),(38129/262144:ℚ),(-2843/524288:ℚ)⟩ ![⟨(8142562126586,8142562126601),
    (9236907225873,9236907225889),
    (9302363448628,9302363448643)⟩,⟨(7312704765610,7312704765629),
    (8949805812521,8949805812542),
    (8868320045419,8868320045442)⟩,⟨(9761302400564,9761302400569),
    (9942282871676,9942282871680),
    (9880111355896,9880111355901)⟩,⟨(9335262894456,9335262894463),
    (9787617981236,9787617981243),
    (9710927318290,9710927318298)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩])))) (.leaf (.direct ⟨(15609087/16777216:ℚ),(17625/131072:ℚ),(-19287/1048576:ℚ)⟩ ![⟨(8231095205093,8231095205107),
    (9273650125728,9273650125744),
    (9339761295493,9339761295507)⟩,⟨(7227967258862,7227967258881),
    (8911254859330,8911254859352),
    (8830389138172,8830389138195)⟩,⟨(9666999795631,9666999795636),
    (9907018002382,9907018002387),
    (9844480889312,9844480889318)⟩,⟨(9242505523229,9242505523237),
    (9751748195890,9751748195897),
    (9675066529163,9675066529172)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (8955486226506,8955486226527),
    (9053944576526,9053944576545)⟩,⟨(7921433907345,7921433907360),
    (9151649036351,9151649036368),
    (9200224629603,9200224629620)⟩]))
private theorem cover_1110111011101101 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101101 0 r_1110111011101101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_1110111011101101) (p:=p_1110111011101101) (r:=r_1110111011101101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_1110111011101101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_111011101110110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110110 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_111011101110110 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110110 0 r_111011101110110 :=
  seam_chart_parameter_half_eq (p:=p_111011101110110) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011101100 cover_1110111011101101

private def p_111011101110111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110111 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_111011101110111 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110111 0 r_111011101110111 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_111011101110111 0).Contains t := hp 0
  have hd : (p_111011101110111 1).Contains d := hp 1
  have he : (p_111011101110111 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_111011101110111,r_111011101110111,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (53/64:ℝ) (27/32:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (111/128:ℝ) (7/8:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/100:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (5133/10000:ℝ) (-207/5000:ℝ) (-943/5000:ℝ) (23/100:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(53/64:ℝ)) (bHi:=(27/32:ℝ)) (cLo:=(111/128:ℝ)) (cHi:=(7/8:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_11101110111011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111011 : RayRectangle := ⟨⟨(53/64:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111011 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111011 0 r_11101110111011 :=
  seam_corner_chart_half_eq (r:=r_11101110111011) true
  (by decide +kernel) (by decide +kernel) cover_111011101110110 cover_111011101110111

private def p_1110111011101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011101 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_1110111011101 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011101 0 r_1110111011101 :=
  seam_corner_chart_half_eq (r:=r_1110111011101) false
  (by decide +kernel) (by decide +kernel) cover_11101110111010 cover_11101110111011

private def p_111011101110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101110 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(27/32:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_111011101110 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101110 0 r_111011101110 :=
  seam_corner_chart_half_eq (r:=r_111011101110) true
  (by decide +kernel) (by decide +kernel) cover_1110111011100 cover_1110111011101

private def p_1110111011110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011110 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(27/32:ℚ),(55/64:ℚ)⟩⟩
private theorem cover_1110111011110 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011110 0 r_1110111011110 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B1110111011110.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B1110111011110.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B1110111011110.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101111100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111100 : RayRectangle := ⟨⟨(27/32:ℚ),(55/64:ℚ)⟩,⟨(55/64:ℚ),(111/128:ℚ)⟩⟩
private theorem cover_111011101111100 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111100 0 r_111011101111100 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B111011101111100.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B111011101111100.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B111011101111100.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_111011101111101000 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/400:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111101000 : RayRectangle := ⟨⟨(27/32:ℚ),(109/128:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_111011101111101000 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111101000 0 r_111011101111101000 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_111011101111101000 0).Contains t := hp 0
  have hd : (p_111011101111101000 1).Contains d := hp 1
  have he : (p_111011101111101000 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_111011101111101000,r_111011101111101000,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (27/32:ℝ) (109/128:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (111/128:ℝ) (7/8:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/400:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (22533/40000:ℝ) (-207/20000:ℝ) (-943/20000:ℝ) (23/400:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(27/32:ℝ)) (bHi:=(109/128:ℝ)) (cLo:=(111/128:ℝ)) (cHi:=(7/8:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_111011101111101001 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111101001 : RayRectangle := ⟨⟨(27/32:ℚ),(109/128:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private def data_111011101111101001 : SeamCornerTree := .leaf (.smooth ⟨(579024699/5000000000000:ℚ),⟨(-130834794591/10000000000000:ℚ),(-6120521871/2500000000000:ℚ)⟩,(27/32:ℚ),![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(8035355775031,8035355775046),
    (9200224629603,9200224629620),
    (9248618931175,9248618931191)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩]⟩ ⟨(27/64:ℚ),(1/2:ℚ),(14307467972778,14307467972912)⟩)
private theorem cover_111011101111101001 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111101001 0 r_111011101111101001 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_111011101111101001) (p:=p_111011101111101001) (r:=r_111011101111101001) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_111011101111101001.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_11101110111110100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111110100 : RayRectangle := ⟨⟨(27/32:ℚ),(109/128:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111110100 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111110100 0 r_11101110111110100 :=
  seam_chart_parameter_half_eq (p:=p_11101110111110100) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_111011101111101000 cover_111011101111101001

private def p_11101110111110101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111110101 : RayRectangle := ⟨⟨(27/32:ℚ),(109/128:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private def data_11101110111110101 : SeamCornerTree := .leaf (.direct ⟨(15880575/16777216:ℚ),(147267/1048576:ℚ),(-3229/262144:ℚ)⟩ ![⟨(8255811416597,8255811416610),
    (9294545405575,9294545405590),
    (9339519496042,9339519496056)⟩,⟨(7480635892262,7480635892279),
    (9010304496000,9010304496020),
    (8957836185500,8957836185521)⟩,⟨(9763250028741,9763250028746),
    (9933183002245,9933183002249),
    (9890707728104,9890707728109)⟩,⟨(9397615868001,9397615868008),
    (9798285238316,9798285238323),
    (9748287477963,9748287477970)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7695396914094,7695396914110),
    (9053944576526,9053944576545),
    (9102889814816,9102889814834)⟩,⟨(8035355775031,8035355775046),
    (9200224629603,9200224629620),
    (9248618931175,9248618931191)⟩])
private theorem cover_11101110111110101 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111110101 0 r_11101110111110101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_11101110111110101) (p:=p_11101110111110101) (r:=r_11101110111110101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_11101110111110101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_1110111011111010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011111010 : RayRectangle := ⟨⟨(27/32:ℚ),(109/128:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_1110111011111010 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011111010 0 r_1110111011111010 :=
  seam_chart_parameter_half_eq (p:=p_1110111011111010) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_11101110111110100 cover_11101110111110101

private def p_11101110111110110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111110110 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(111/128:ℚ),(223/256:ℚ)⟩⟩
private theorem cover_11101110111110110 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111110110 0 r_11101110111110110 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B11101110111110110.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B11101110111110110.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B11101110111110110.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_1110111011111011100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/400:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011111011100 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(223/256:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_1110111011111011100 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011111011100 0 r_1110111011111011100 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_1110111011111011100 0).Contains t := hp 0
  have hd : (p_1110111011111011100 1).Contains d := hp 1
  have he : (p_1110111011111011100 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_1110111011111011100,r_1110111011111011100,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (109/128:ℝ) (55/64:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (223/256:ℝ) (7/8:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/400:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (22533/40000:ℝ) (-207/20000:ℝ) (-943/20000:ℝ) (23/400:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(109/128:ℝ)) (bHi:=(55/64:ℝ)) (cLo:=(223/256:ℝ)) (cHi:=(7/8:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

private def p_1110111011111011101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/400:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011111011101 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(223/256:ℚ),(7/8:ℚ)⟩⟩
private def data_1110111011111011101 : SeamCornerTree := .leaf (.direct ⟨(16148845/16777216:ℚ),(157617/1048576:ℚ),(-667/524288:ℚ)⟩ ![⟨(8209899408167,8209899408181),
    (9281639804095,9281639804111),
    (9314130338520,9314130338535)⟩,⟨(7664837675666,7664837675682),
    (9085309412513,9085309412532),
    (9044895381519,9044895381539)⟩,⟨(9842947222014,9842947222018),
    (9957215268960,9957215268964),
    (9926261309782,9926261309787)⟩,⟨(9567405402531,9567405402537),
    (9857179423540,9857179423546),
    (9819015585789,9819015585795)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7808113529097,7808113529113),
    (9102889814816,9102889814834),
    (9151649036351,9151649036368)⟩,⟨(8063929960980,8063929960994),
    (9224444297794,9224444297811),
    (9248618931175,9248618931191)⟩])
private theorem cover_1110111011111011101 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011111011101 0 r_1110111011111011101 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_1110111011111011101) (p:=p_1110111011111011101) (r:=r_1110111011111011101) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_1110111011111011101.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_111011101111101110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/200:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111101110 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(223/256:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_111011101111101110 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111101110 0 r_111011101111101110 :=
  seam_chart_parameter_half_eq (p:=p_111011101111101110) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_1110111011111011100 cover_1110111011111011101

private def p_111011101111101111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(1/200:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111101111 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(223/256:ℚ),(7/8:ℚ)⟩⟩
private def data_111011101111101111 : SeamCornerTree := .leaf (.direct ⟨(7948931/8388608:ℚ),(147813/1048576:ℚ),(-12889/1048576:ℚ)⟩ ![⟨(8320401752822,8320401752835),
    (9327511445102,9327511445117),
    (9360244722512,9360244722527)⟩,⟨(7557646174170,7557646174187),
    (9038204883402,9038204883422),
    (8998006913006,8998006913026)⟩,⟨(9725345309953,9725345309957),
    (9913302762201,9913302762205),
    (9882162835685,9882162835690)⟩,⟨(9451034081769,9451034081776),
    (9812861052009,9812861052015),
    (9774663768209,9774663768216)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7808113529097,7808113529113),
    (9102889814816,9102889814834),
    (9151649036351,9151649036368)⟩,⟨(8063929960980,8063929960994),
    (9224444297794,9224444297811),
    (9248618931175,9248618931191)⟩])
private theorem cover_111011101111101111 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111101111 0 r_111011101111101111 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_111011101111101111) (p:=p_111011101111101111) (r:=r_111011101111101111) (main:=0)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_111011101111101111.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

private def p_11101110111110111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111110111 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(223/256:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111110111 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111110111 0 r_11101110111110111 :=
  seam_chart_parameter_half_eq (p:=p_11101110111110111) 1
  (by intro i; fin_cases i <;> decide +kernel) (by intro i; fin_cases i <;> decide +kernel) cover_111011101111101110 cover_111011101111101111

private def p_1110111011111011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011111011 : RayRectangle := ⟨⟨(109/128:ℚ),(55/64:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_1110111011111011 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011111011 0 r_1110111011111011 :=
  seam_corner_chart_half_eq (r:=r_1110111011111011) true
  (by decide +kernel) (by decide +kernel) cover_11101110111110110 cover_11101110111110111

private def p_111011101111101 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111101 : RayRectangle := ⟨⟨(27/32:ℚ),(55/64:ℚ)⟩,⟨(111/128:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_111011101111101 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111101 0 r_111011101111101 :=
  seam_corner_chart_half_eq (r:=r_111011101111101) false
  (by decide +kernel) (by decide +kernel) cover_1110111011111010 cover_1110111011111011

private def p_11101110111110 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111110 : RayRectangle := ⟨⟨(27/32:ℚ),(55/64:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111110 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111110 0 r_11101110111110 :=
  seam_corner_chart_half_eq (r:=r_11101110111110) true
  (by decide +kernel) (by decide +kernel) cover_111011101111100 cover_111011101111101

private def p_11101110111111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111111 : RayRectangle := ⟨⟨(55/64:ℚ),(7/8:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111111 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111111 0 r_11101110111111 :=
  by
  intro e t d hp x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamCompressedSlab1Packet2C0B11101110111111.verified x y hx hy
  refine ⟨h,seam_corner_indexed_profiles_sound (D:=(23:ℚ)) (W:=HlawkaSeamCompressedSlab1Packet2C0B11101110111111.weights)
    (A:=HlawkaSeamCompressedSlab1Packet2C0B11101110111111.coeffs) _ hp ?_ ?_ H⟩
  · decide +kernel
  · decide +kernel

private def p_1110111011111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011111 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(55/64:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_1110111011111 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011111 0 r_1110111011111 :=
  seam_corner_chart_half_eq (r:=r_1110111011111) false
  (by decide +kernel) (by decide +kernel) cover_11101110111110 cover_11101110111111

private def p_111011101111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111011101111 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(27/32:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_111011101111 :
    SeamCornerChart criticalQ (23:ℚ) p_111011101111 0 r_111011101111 :=
  seam_corner_chart_half_eq (r:=r_111011101111) true
  (by decide +kernel) (by decide +kernel) cover_1110111011110 cover_1110111011111

private def p_11101110111 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_11101110111 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(27/32:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_11101110111 :
    SeamCornerChart criticalQ (23:ℚ) p_11101110111 0 r_11101110111 :=
  seam_corner_chart_half_eq (r:=r_11101110111) false
  (by decide +kernel) (by decide +kernel) cover_111011101110 cover_111011101111

private def p_1110111011 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_1110111011 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(13/16:ℚ),(7/8:ℚ)⟩⟩
private theorem cover_1110111011 :
    SeamCornerChart criticalQ (23:ℚ) p_1110111011 0 r_1110111011 :=
  seam_corner_chart_half_eq (r:=r_1110111011) true
  (by decide +kernel) (by decide +kernel) cover_11101110110 cover_11101110111

theorem verified :
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((13/16:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) → (((13/16:ℚ):ℝ)≤y ∧ y≤((7/8:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2) := by
  intro e t d he ht hd x y hx hy
  have hp : p_1110111011.Contains ![t,d,e] := by
    intro i
    fin_cases i
    · exact ht
    · simpa [p_1110111011,RatInterval.Contains] using hd
    · simpa [p_1110111011,RatInterval.Contains,Matrix.cons_val_two] using he
  exact cover_1110111011 e t d hp x y hx hy

end HlawkaSeamCompressedSlab1Packet2C0
end

section
open HlawkaSchatten.Threshold
namespace HlawkaSeamCompressedSlab1Packet2C1

private def config : SeamCornerConfig :=
  ⟨(23:ℚ), (780239/492276:ℚ), (301994/190537:ℚ),
    (1/8:ℚ), (4/3:ℚ), (16352500871850,16352500872000)⟩

private def p_111010 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_111010 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩
private def data_111010 : SeamCornerTree := .ray true (.leaf (.direct ⟨(43593/65536:ℚ),(14073/16384:ℚ),(181/2048:ℚ)⟩ ![⟨(4882721978686,4882721978713),
    (7232965993784,7232965993830),
    (8100204561144,8100204561179)⟩,⟨(3216165516568,3216165516595),
    (7133042599330,7133042599377),
    (5990072593148,5990072593207)⟩,⟨(12935728451693,12935728451718),
    (11613622289932,11613622289966),
    (10353975153478,10353975153487)⟩,⟨(1493896178298,1493896178320),
    (6082528167118,6082528167176),
    (3610175300654,3610175300724)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩])) (.leaf (.direct ⟨(45313/65536:ℚ),(3457/4096:ℚ),(1855/16384:ℚ)⟩ ![⟨(6312114608114,6312114608137),
    (8033400577858,8033400577893),
    (8829689252182,8829689252205)⟩,⟨(4771265327572,4771265327599),
    (8126436868003,8126436868037),
    (7067703587901,7067703587949)⟩,⟨(11040773090019,11040773090029),
    (11003009373227,11003009373249),
    (9712846165425,9712846165433)⟩,⟨(2716700382071,2716700382098),
    (7173048524522,7173048524569),
    (5061867327135,5061867327201)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩]))
private theorem cover_111010 :
    SeamCornerChart criticalQ (23:ℚ) p_111010 2 r_111010 :=
  seam_critical_chart_restricted_numeric (c:=config) (a:=(4/25:ℚ)) (b:=(9/50:ℚ))
  (data:=data_111010) (p:=p_111010) (r:=r_111010) (main:=2)
  (by norm_num [config]) (by norm_num [config])
  criticalQ_tight_rational_bounds.1 criticalQ_tight_rational_bounds.2
  (by norm_num [config]) (by norm_num) (by norm_num)
  (by decide +kernel) (by decide +kernel) (by
    intro required
    have H : data_111010.requiresDiagonal=false := by decide +kernel
    rw [H] at required
    cases required)

theorem verified :
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((3/4:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![x,y,1]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2) := by
  intro e t d he ht hd x y hx hy
  have hp : p_111010.Contains ![t,d,e] := by
    intro i
    fin_cases i
    · exact ht
    · simpa [p_111010,RatInterval.Contains] using hd
    · simpa [p_111010,RatInterval.Contains,Matrix.cons_val_two] using he
  exact cover_111010 e t d hp x y hx hy

end HlawkaSeamCompressedSlab1Packet2C1
end

section
open HlawkaSchatten.Threshold
namespace HlawkaSeamCompressedSlab1Packet2C2

private def config : SeamCornerConfig :=
  ⟨(23:ℚ), (780239/492276:ℚ), (301994/190537:ℚ),
    (1/8:ℚ), (4/3:ℚ), (16352500871850,16352500872000)⟩

private def p_0100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_0100 : RayRectangle := ⟨⟨(-1:ℚ),(-1/2:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩
private theorem cover_0100 :
    SeamCornerChart criticalQ (23:ℚ) p_0100 0 r_0100 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_0100 0).Contains t := hp 0
  have hd : (p_0100 1).Contains d := hp 1
  have he : (p_0100 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_0100,r_0100,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (-1:ℝ) (-1/2:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (0:ℝ) (1/2:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/100:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (5133/10000:ℝ) (-207/5000:ℝ) (-943/5000:ℝ) (23/100:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(-1:ℝ)) (bHi:=(-1/2:ℝ)) (cLo:=(0:ℝ)) (cHi:=(1/2:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

theorem verified :
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2) := by
  intro e t d he ht hd x y hx hy
  have hp : p_0100.Contains ![t,d,e] := by
    intro i
    fin_cases i
    · exact ht
    · simpa [p_0100,RatInterval.Contains] using hd
    · simpa [p_0100,RatInterval.Contains,Matrix.cons_val_two] using he
  exact cover_0100 e t d hp x y hx hy

end HlawkaSeamCompressedSlab1Packet2C2
end

section
open HlawkaSchatten.Threshold
namespace HlawkaSeamCompressedSlab1Packet2C3

private def config : SeamCornerConfig :=
  ⟨(23:ℚ), (780239/492276:ℚ), (301994/190537:ℚ),
    (1/8:ℚ), (4/3:ℚ), (16352500871850,16352500872000)⟩

private def p_010100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_010100 : RayRectangle := ⟨⟨(-1/2:ℚ),(-1/4:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩
private theorem cover_010100 :
    SeamCornerChart criticalQ (23:ℚ) p_010100 0 r_010100 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_010100 0).Contains t := hp 0
  have hd : (p_010100 1).Contains d := hp 1
  have he : (p_010100 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_010100,r_010100,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (-1/2:ℝ) (-1/4:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (0:ℝ) (1/4:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/100:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (5133/10000:ℝ) (-207/5000:ℝ) (-943/5000:ℝ) (23/100:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(-1/2:ℝ)) (bHi:=(-1/4:ℝ)) (cLo:=(0:ℝ)) (cHi:=(1/4:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

theorem verified :
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((-1/2:ℚ):ℝ)≤x ∧ x≤((-1/4:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2) := by
  intro e t d he ht hd x y hx hy
  have hp : p_010100.Contains ![t,d,e] := by
    intro i
    fin_cases i
    · exact ht
    · simpa [p_010100,RatInterval.Contains] using hd
    · simpa [p_010100,RatInterval.Contains,Matrix.cons_val_two] using he
  exact cover_010100 e t d hp x y hx hy

end HlawkaSeamCompressedSlab1Packet2C3
end

section
open HlawkaSchatten.Threshold
namespace HlawkaSeamCompressedSlab1Packet2C4

private def config : SeamCornerConfig :=
  ⟨(23:ℚ), (780239/492276:ℚ), (301994/190537:ℚ),
    (1/8:ℚ), (4/3:ℚ), (16352500871850,16352500872000)⟩

private def p_01010100 : SeamParameterBox := ![⟨(4/25:ℚ),(9/50:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩,⟨(0:ℚ),(1/100:ℚ)⟩]
private def r_01010100 : RayRectangle := ⟨⟨(-1/4:ℚ),(-1/8:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩
private theorem cover_01010100 :
    SeamCornerChart criticalQ (23:ℚ) p_01010100 0 r_01010100 :=
  by
  intro e t d hp x y hx hy
  have ht : (p_01010100 0).Contains t := hp 0
  have hd : (p_01010100 1).Contains d := hp 1
  have he : (p_01010100 2).Contains e := hp 2
  norm_num [RatInterval.Contains,p_01010100,r_01010100,Rat.cast_div,Rat.cast_neg,
    Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Matrix.cons_val_two] at hx hy ht hd he
  have ha : (1:ℝ)∈Set.Icc (1:ℝ) (1:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hb : (x:ℝ)∈Set.Icc (-1/4:ℝ) (-1/8:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hc : (y:ℝ)∈Set.Icc (0:ℝ) (1/8:ℝ) := by
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hκ : (29/50:ℝ)≤criticalQ-1 := by
    have hq := criticalQ_tight_rational_bounds.1
    norm_num [Rat.cast_div,Rat.cast_ofNat] at hq
    linarith only [hq]
  have H : pairedMomentResidual criticalQ ((23:ℝ)*d) t (1:ℝ) (x:ℝ) (y:ℝ)≤0 := by
    refine pairedMomentResidual_nonpos_of_order (Cmax:=(23/100:ℝ)) (tLo:=(4/25:ℝ))
      (tHi:=(9/50:ℝ)) (κ:=29/50) criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
      (mul_nonneg (by norm_num) (by linarith only [hd.1])) (by linarith only [hd.2]) (by norm_num)
      (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩)
      (abs_le.mpr ⟨by linarith only [hb.1],by linarith only [hb.2]⟩)
      (by linarith only [hb.2,hc.1]) (by linarith only [hc.2,ha.1])
      ht.1 ht.2 (by norm_num) hκ ?_ ?_
    · intro _
      have H : 0≤pairedQuadratic (5133/10000:ℝ) (-207/5000:ℝ) (-943/5000:ℝ) (23/100:ℝ) 0 (1:ℝ) (x:ℝ) (y:ℝ) := by
        refine pairedQuadratic_nonneg_of_corners (aLo:=(1:ℝ)) (aHi:=(1:ℝ)) (bLo:=(-1/4:ℝ)) (bHi:=(-1/8:ℝ)) (cLo:=(0:ℝ)) (cHi:=(1/8:ℝ)) (by norm_num) ha hb hc ?_
        rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> norm_num [pairedQuadratic]
      unfold pairedQuadratic at H
      nlinarith only [H]
    · intro hs
      linarith only [ha.1,ha.2,hb.1,hb.2,hs]
  apply seam_budget_of_paired (by linarith only [he.1])
  simpa [rayPoint,Matrix.cons_val_two,Rat.cast_ofNat] using (H)

theorem verified :
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((-1/4:ℚ):ℝ)≤x ∧ x≤((-1/8:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2) := by
  intro e t d he ht hd x y hx hy
  have hp : p_01010100.Contains ![t,d,e] := by
    intro i
    fin_cases i
    · exact ht
    · simpa [p_01010100,RatInterval.Contains] using hd
    · simpa [p_01010100,RatInterval.Contains,Matrix.cons_val_two] using he
  exact cover_01010100 e t d hp x y hx hy

end HlawkaSeamCompressedSlab1Packet2C4
end

theorem solution :
    (∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((13/16:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) → (((13/16:ℚ):ℝ)≤y ∧ y≤((7/8:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2)) ∧
    (∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((3/4:ℚ):ℝ)≤x ∧ x≤((7/8:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![x,y,1]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2)) ∧
    (∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2)) ∧
    (∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((-1/2:ℚ):ℝ)≤x ∧ x≤((-1/4:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2)) ∧
    (∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x y : ℝ, (((-1/4:ℚ):ℝ)≤x ∧ x≤((-1/8:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) →
    let D : ℝ := (23:ℚ)
    let z : Fin 3 → ℝ := ![1,x,y]
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2)) := ⟨HlawkaSeamCompressedSlab1Packet2C0.verified,HlawkaSeamCompressedSlab1Packet2C1.verified,HlawkaSeamCompressedSlab1Packet2C2.verified,HlawkaSeamCompressedSlab1Packet2C3.verified,HlawkaSeamCompressedSlab1Packet2C4.verified⟩

#print axioms solution

