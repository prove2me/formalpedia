-- Prove2me | solution 1 for Hlawka350.b2r10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:45:40.624027+00:00
-- url     : https://prove2.me/submissions/c834b0d9-e7e6-4978-833d-d9ff9c3db651

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

open scoped BigOperators

namespace HlawkaSchatten.LinearCertificate

structure Row (n : ℕ) where
  coefficient : Fin n → ℚ
  bound : ℚ

noncomputable def Row.eval {n : ℕ} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (r.coefficient j : ℝ)*x j

def combined {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ) : Row n where
  coefficient j := ∑ i, weights i*(rows i).coefficient j
  bound := ∑ i, weights i*(rows i).bound

def certificateBound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) : ℚ :=
  (combined rows weights).bound + limit*(∑ j, |goal.coefficient j-(combined rows weights).coefficient j|)

theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate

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

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)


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

def powerGridPoint (n : ℕ) (i : Fin (n+1)) : ℚ := 1+(i.val:ℚ)/n

structure PowerGrid (n : ℕ) where
  data : Fin (n+1) → ℕ × ℕ

def PowerGrid.cert {n : ℕ} (grid : PowerGrid n) (i : Fin (n+1)) : PowerIntervalCertificate :=
  powerIntervalFromScaled (powerGridPoint n i) (grid.data i)

def PowerGrid.Valid {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Prop :=
  (∀ i,(grid.cert i).Valid (powerGridPoint n i) lo hi) ∧
    0<(grid.cert (Fin.last n)).values.lo

instance {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Decidable (grid.Valid lo hi) := by
  unfold PowerGrid.Valid
  infer_instance

structure MantissaCell (n : ℕ) where
  base : LogWitness
  index : Fin n

def MantissaCell.mantissa {n : ℕ} (c : MantissaCell n) : ℚ := (c.base.num:ℚ)/c.base.den
def MantissaCell.left {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.castSucc
def MantissaCell.right {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.succ
def MantissaCell.fraction {n : ℕ} (c : MantissaCell n) : ℚ := (c.right-c.mantissa)/(c.right-c.left)

def MantissaCell.Valid {n : ℕ} (c : MantissaCell n) (x : ℚ) : Prop :=
  c.base.Valid x ∧ c.left≤c.mantissa ∧ c.mantissa≤c.right

instance {n : ℕ} (c : MantissaCell n) (x : ℚ) : Decidable (c.Valid x) := by
  unfold MantissaCell.Valid
  infer_instance

def mantissaCell (n : ℕ) (h : 0<n) (x : ℚ) : MantissaCell n :=
  let a := logWitnessFor x
  let j := (((a.num:ℚ)/a.den-1)*(n:ℚ)).floor.toNat
  ⟨a,⟨min (n-1) j,(Nat.min_le_left _ _).trans_lt (Nat.sub_lt h (by decide))⟩⟩

theorem PowerGrid.last_is_two {n : ℕ} (hn : 0<n) : powerGridPoint n (Fin.last n)=2 := by
  have hN : (0:ℚ)<n := by exact_mod_cast hn
  unfold powerGridPoint
  change 1+(n:ℚ)/n=2
  rw [div_self hN.ne']
  norm_num


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q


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


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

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

set_option autoImplicit false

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem rpow_quadratic_upper {q a x : ℝ} (hq : 1<q) (hq₂ : q≤2) (ha : 0<a) (hax : a≤x) :
    x^q≤a^q*(1+q*(x/a-1)+(q*(q-1)/2)*(x/a-1)^2) := by
  have hx : 0≤x := ha.le.trans hax
  have H := moment_taylor_upper_smooth (q:=q) (B:=a) (x:=a) (d:=x-a)
    hq hq₂ ha (Or.inl ⟨le_rfl,by linarith only [hax]⟩)
  rw [show a+(x-a)=x by ring] at H
  simp only [moment,abs_of_nonneg hx,abs_of_pos ha,signedMoment,if_pos ha.le] at H
  rw [Real.rpow_sub ha q 1,Real.rpow_sub ha q 2,Real.rpow_one,Real.rpow_two] at H
  convert H using 1
  field_simp [ha.ne'] <;> ring

def supportPowerUpper {n : ℕ} (grid : PowerGrid n) (c : MantissaCell n) (q : ℚ) : ℚ :=
  let d := c.mantissa/c.left-1
  (grid.cert c.index.castSucc).values.hi*(1+q*d+q*(q-1)/2*d^2)*
    (grid.cert (Fin.last n)).values.lo ^ c.base.shift

/-- The table gives one power at the left endpoint of the mantissa cell.
    A quadratic upper Taylor bound handles every interior support value. -/
theorem supportPowerUpper_sound {n : ℕ} {grid : PowerGrid n} {x q : ℚ}
    (hn : 0 < n) (hq : 1<q) (hq₂ : q≤2) (hg : grid.Valid q q)
    (c : MantissaCell n) (hc : c.Valid x) (hk : c.base.shift≤0) :
    (x:ℝ)^(q:ℝ)≤(supportPowerUpper grid c q : ℝ) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hq₂' : (q:ℝ)≤2 := by exact_mod_cast hq₂
  have hq₀ : 0<q := zero_lt_one.trans hq
  have ha : 0<(c.left:ℝ) := by
    unfold MantissaCell.left powerGridPoint
    push_cast
    positivity
  have hax : (c.left:ℝ)≤(c.mantissa:ℝ) := by exact_mod_cast hc.2.1
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hExp : ((2:ℝ)^c.base.shift)^(q:ℝ)=(2^(q:ℝ))^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul (by norm_num),Real.rpow_intCast]
  have hA := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  have hb := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  rw [PowerGrid.last_is_two hn] at hb
  let B : ℝ := ((grid.cert (Fin.last n)).values.lo : ℝ)
  have hB : 0<B := by
    change (0:ℝ)<((grid.cert (Fin.last n)).values.lo:ℝ)
    exact_mod_cast hg.2
  have h₂ : (0:ℝ)<2^(q:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hScale : (2^(q:ℝ))^c.base.shift≤B^c.base.shift := by
    let k := -c.base.shift
    have hPow : B^k≤(2^(q:ℝ))^k := zpow_le_zpow_left₀ (neg_nonneg.mpr hk) hB.le (by simpa using hb.1)
    calc
      _ = ((2^(q:ℝ))^k)⁻¹ := by rw [←zpow_neg]; simp [k]
      _ ≤ (B^k)⁻¹ := (inv_le_inv₀ (zpow_pos h₂ _) (zpow_pos hB _)).mpr hPow
      _ = _ := by rw [←zpow_neg]; simp [k]
  have hd : 0≤(c.mantissa:ℝ)/(c.left:ℝ)-1 :=
    sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa using hax))
  have hpoly : 0≤1+(q:ℝ)*((c.mantissa:ℝ)/(c.left:ℝ)-1)+
      (q:ℝ)*(q-1)/2*((c.mantissa:ℝ)/(c.left:ℝ)-1)^2 := by positivity
  have hUpper := (rpow_quadratic_upper hq' hq₂' ha hax).trans
    (mul_le_mul_of_nonneg_right hA.2 hpoly)
  rw [hx,Real.mul_rpow (ha.le.trans hax) (zpow_nonneg (by norm_num) _),hExp]
  unfold supportPowerUpper
  push_cast
  exact mul_le_mul hUpper hScale (zpow_nonneg h₂.le _)
    (mul_nonneg (Real.rpow_nonneg ha.le _ |>.trans hA.2) hpoly)


end HlawkaSchatten.MiddlePrimal

end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4
abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
noncomputable section
theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]

theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]

theorem lpNorm_affine_rectangle {p a l u l' u' c b b' : ℝ} (ha : 1 ≤ a) (hap : a ≤ p)
    (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    {x y : ℝ} (hxL : l ≤ x) (hxU : x ≤ u) (hyL : l' ≤ y) (hyU : y ≤ u') :
    lpNorm p ![1,x,y] ≤ c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hconv := convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha
  have interpolate {f g : Fin 3 → ℝ} {r s rBound sBound : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
      (hf : lpNorm a f ≤ rBound) (hg : lpNorm a g ≤ sBound) :
      lpNorm a (r • f+s • g) ≤ r*rBound+s*sBound := by
    have hh := hconv.2 (Set.mem_univ f) (Set.mem_univ g) hr hs hrs
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hf hr) (mul_le_mul_of_nonneg_left hg hs))
  let t := (x-l)/(u-l)
  let s := (y-l')/(u'-l')
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) (sub_pos.mpr hlu).le
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyL) (sub_pos.mpr hlu').le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (by linarith only [hxU])
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlu')).mpr (by linarith only [hyU])
  have htt : (1-t)*l+t*u=x := by
    dsimp [t]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
  have hss : (1-s)*l'+s*u'=y := by
    dsimp [s]; field_simp [sub_ne_zero.mpr hlu'.ne']; ring
  have hY (z : ℝ) : (1-s) • ![1,z,l']+s • ![1,z,u'] = ![1,z,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, hss] <;> ring
  have hX : (1-t) • ![1,l,y]+t • ![1,u,y] = ![1,x,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, htt] <;> ring
  have hL : lpNorm a ![1,l,y] ≤ c+b*l+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hll hluC
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have hU : lpNorm a ![1,u,y] ≤ c+b*u+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hul huu
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have h := interpolate (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1) hL hU
  rw [hX] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [← htt]; ring

theorem chart_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1 ≤ a) (hap : a ≤ p) (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hm : 0 < signedPair X signs i (orders i 0))
    (hZ : l*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hZZ : signedPair X signs i (orders i 1) ≤ u*signedPair X signs i (orders i 0))
    (hW : l'*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hWW : signedPair X signs i (orders i 2) ≤ u'*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ c*signedPair X signs i (orders i 0)+
      b*signedPair X signs i (orders i 1)+b'*signedPair X signs i (orders i 2) := by
  let M := signedPair X signs i (orders i 0)
  let U := signedPair X signs i (orders i 1)
  let V := signedPair X signs i (orders i 2)
  have hM : 0 < M := hm
  have h : lpNorm p ![1,U/M,V/M] ≤ c+b*(U/M)+b'*(V/M) :=
    lpNorm_affine_rectangle ha hap hlu hlu' hll hluC hul huu
      ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
      ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW)
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i) ≤ c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V] ≤ c*M+b*U+b'*V
  rw [← hs, lpNorm_smul (by linarith only [ha,hap] : 0 < p), abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring

end
end HlawkaSchatten.DiagonalCutoff4

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure SupportCertificate (n : ℕ) where
  weights : Fin 3 → ℚ
  cells : Fin 3 → MantissaCell n
  powers : Fin 3 → ℚ

def SupportCertificate.Valid {n : ℕ} (s : SupportCertificate n) (grid : PowerGrid n)
    (q : ℚ) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    ((s.weights i = 0 ∧ s.powers i = 0) ∨
      ((s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0 ∧
        supportPowerUpper grid (s.cells i) q ≤ s.powers i))) ∧
  (∑ i,s.powers i) ≤ 1

instance {n : ℕ} (s : SupportCertificate n) (grid : PowerGrid n) (q : ℚ) :
    Decidable (s.Valid grid q) := by
  unfold SupportCertificate.Valid
  infer_instance

theorem SupportCertificate.sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ}
    (hn : 0<n) (hb : 1<b) (hq : 1<q) (hq₂ : q≤2) (hCoeff : b/(b-1)=q)
    (hg : grid.Valid q q) (s : SupportCertificate n) (hs : s.Valid grid q)
    {p : ℝ} (hp : 1<p) (hpb : p≤b) (x : Fin 3 → ℝ) :
    (∑ i,(s.weights i:ℝ)*x i)≤lpNorm p x := by
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have hq' : (0:ℝ)<q := by exact_mod_cast zero_lt_one.trans hq
  have hord : (b:ℝ)/((b:ℝ)-1)=(q:ℝ) := by exact_mod_cast hCoeff
  apply DiagonalCutoff12.norm_support_interval hp hb' hpb (fun i => (s.weights i:ℝ)) x
  · intro i
    exact_mod_cast (hs.1 i).1
  rw [hord]
  have H (i : Fin 3) : |(s.weights i:ℝ)|^(q:ℝ)≤(s.powers i:ℝ) := by
    rcases (hs.1 i).2 with hz | h
    · simp only [hz.1,hz.2,Rat.cast_zero,abs_zero,Real.zero_rpow hq'.ne']
      exact le_rfl
    · have U := supportPowerUpper_sound hn hq hq₂ hg (s.cells i) h.1 h.2.1
      rw [Rat.cast_abs] at U
      exact U.trans (by exact_mod_cast h.2.2)
  exact (Finset.sum_le_sum fun i _ => H i).trans (by exact_mod_cast hs.2)

def packedSupportCertificate {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (q : ℚ)
    (coefficients : Fin 3 → ℤ) : SupportCertificate n :=
  let w (i : Fin 3) := (coefficients i:ℚ)/100000000
  let c (i : Fin 3) := mantissaCell n hn |w i|
  ⟨w,c,fun i => if w i=0 then 0 else supportPowerUpper grid (c i) q⟩


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

abbrev FrameForm := Fin 16 → ℚ

noncomputable def dotForm (f : FrameForm) (z : Fin 16 → ℝ) : ℝ := ∑ i,(f i:ℝ)*z i

def unitForm (i : Fin 16) : FrameForm := fun j => if j=i then 1 else 0

def coordinateIndex (i j : Fin 3) : Fin 16 := ⟨3*i.val+j.val,by omega⟩
def rowIndex (i : Fin 3) : Fin 16 := ⟨9+i.val,by omega⟩
def pairIndex (i : Fin 3) : Fin 16 := ⟨12+i.val,by omega⟩

def coordForm (i j : Fin 3) : FrameForm := unitForm (coordinateIndex i j)
def rowForm (i : Fin 3) : FrameForm := unitForm (rowIndex i)
def pairNormForm (i : Fin 3) : FrameForm := unitForm (pairIndex i)
def totalNormForm : FrameForm := unitForm 15
def totalForm (j : Fin 3) : FrameForm := coordForm 0 j + coordForm 1 j + coordForm 2 j
def pairCoordForm (i j : Fin 3) : FrameForm := totalForm j-coordForm i j
def signedPairForm (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : FrameForm :=
  fun k => (if s i j then 1 else -1)*pairCoordForm i j k

noncomputable def chartPoint (p : ℝ) (X : Matrix3) : Fin 16 → ℝ := ![
  X 0 0, X 0 1, X 0 2, X 1 0, X 1 1, X 1 2, X 2 0, X 2 1, X 2 2,
  lpNorm p (X 0), lpNorm p (X 1), lpNorm p (X 2),
  lpNorm p (pair X 0), lpNorm p (pair X 1), lpNorm p (pair X 2), lpNorm p (total X)]

@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_zero (z : Fin 16 → ℝ) : dotForm 0 z=0 := by simp [dotForm]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl

@[simp] theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]

def asRow (c : FrameForm) (bound : ℚ := 0) : Row 16 := ⟨c,bound⟩

@[simp] theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

@[simp] theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure ChartParameters where
  k : ℚ
  A : ℚ
  d : ℚ
  firstTail : ℚ
  secondTail : ℚ

structure ChartFacts (θ : ChartParameters) (p : ℝ) (X : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) : Prop where
  pOne : 1≤p
  ALimit : θ.A≤3
  chart : OrderedChart p θ.k θ.A θ.d X o s
  fullCap : ∀ i,lpNorm p (pair X i)≤signedPair X s i (o i 0)+
    (θ.firstTail:ℝ)*signedPair X s i (o i 1)+(θ.secondTail:ℝ)*signedPair X s i (o i 2)

inductive BaseRule where
  | totalCap | totalOne
  | bound (j : Fin 16) (upper : Bool)
  | rowTotal (i : Fin 3) | pairPlusRow (i : Fin 3) | pairTotal (i : Fin 3) | totalPair (i : Fin 3)
  | reverseTriangle (i : Fin 3) (swap : Bool)
  | pairNonneg (i : Fin 3) | rowNonneg (i : Fin 3)
  | entryBound (i j : Fin 3) (upper : Bool)
  | columnBound (j : Fin 3) (upper : Bool)
  | smallestNonneg (i : Fin 3) | smallestMiddle (i : Fin 3) | middleLargest (i : Fin 3)
  | largestLeNorm (i : Fin 3) | largestGeFraction (i : Fin 3) | fullCap (i : Fin 3)
  | sumRow (positive : Bool)

def cyclicOther (i : Fin 3) (swap : Bool) : Fin 3 :=
  if swap then ![2,2,1] i else ![1,0,0] i

private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide

def signedForm (b : Bool) (f : FrameForm) : FrameForm := if b then f else -f

def sumRowForm : FrameForm := rowForm 0+rowForm 1+rowForm 2

def BaseRule.row (θ : ChartParameters) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) :
    BaseRule → Row 16
  | .totalCap => asRow totalNormForm θ.A
  | .totalOne => asRow (-totalNormForm) (-1)
  | .bound j b => asRow (signedForm b (unitForm j)) 3
  | .rowTotal i => asRow (rowForm i-totalNormForm)
  | .pairPlusRow i => asRow (pairNormForm i+rowForm i) 3
  | .pairTotal i => asRow (pairNormForm i-totalNormForm-rowForm i)
  | .totalPair i => asRow (totalNormForm-rowForm i-pairNormForm i)
  | .reverseTriangle i b => asRow (rowForm (cyclicOther i b)-rowForm (cyclicOther i (!b))-pairNormForm i)
  | .pairNonneg i => asRow (-pairNormForm i)
  | .rowNonneg i => asRow (-rowForm i)
  | .entryBound i j b => asRow (signedForm b (coordForm i j)-rowForm i)
  | .columnBound j b => asRow (signedForm b (totalForm j)-totalNormForm)
  | .smallestNonneg i => asRow (-(signedPairForm s i (o i 2)))
  | .smallestMiddle i => asRow (signedPairForm s i (o i 2)-signedPairForm s i (o i 1))
  | .middleLargest i => asRow (signedPairForm s i (o i 1)-signedPairForm s i (o i 0))
  | .largestLeNorm i => asRow (signedPairForm s i (o i 0)-pairNormForm i)
  | .largestGeFraction i => asRow ((fun j => θ.d*pairNormForm i j)-signedPairForm s i (o i 0))
  | .fullCap i => asRow (pairNormForm i-signedPairForm s i (o i 0)-
      (fun j => θ.firstTail*signedPairForm s i (o i 1) j)-
      (fun j => θ.secondTail*signedPairForm s i (o i 2) j))
  | .sumRow b => asRow (signedForm b sumRowForm) (if b then 3 else -3)

theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]

def objectiveRow (k L : ℚ) : Row 16 := asRow
  ((fun j => k*(pairNormForm 0+pairNormForm 1+pairNormForm 2) j)-totalNormForm) L

theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure RatioBounds where
  loM : ℚ
  hiM : ℚ
  loS : ℚ
  hiS : ℚ

abbrev RatioRanges := Fin 3 → RatioBounds

def RatioRanges.Contains (R : RatioRanges) (X : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ i, ((R i).loM:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1) ∧
    signedPair X s i (o i 1)≤((R i).hiM:ℝ)*signedPair X s i (o i 0) ∧
      ((R i).loS:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 2) ∧
        signedPair X s i (o i 2)≤((R i).hiS:ℝ)*signedPair X s i (o i 0)

def tailRatioRanges (hi : ℚ) : RatioRanges := fun _ => ⟨0,hi,0,hi⟩

theorem RatioRanges.start_contains {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s) :
    (tailRatioRanges 1).Contains X o s := by
  intro i
  have H := h.chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
    And.intro (H.1.trans H.2.1) (And.intro H.2.2 (And.intro H.1 (H.2.1.trans H.2.2)))

def RatioBounds.cut (r : RatioBounds) (small upper : Bool) : RatioBounds :=
  if small then
    let mid := (r.loS+r.hiS)/2
    if upper then {r with loS := mid} else {r with hiS := mid}
  else
    let mid := (r.loM+r.hiM)/2
    if upper then {r with loM := mid} else {r with hiM := mid}

def RatioRanges.bisect (R : RatioRanges) (i : Fin 3) (small upper : Bool) : RatioRanges :=
  Function.update R i ((R i).cut small upper)

theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k

structure AffineCap where
  constant : ℚ
  middle : ℚ
  small : ℚ

def ratioRow (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) (R : RatioRanges) (i : Fin 3)
    (small upper : Bool) : Row 16 :=
  let U := signedPairForm s i (o i (if small then 2 else 1))
  let M := signedPairForm s i (o i 0)
  let c := if small then (if upper then (R i).hiS else (R i).loS)
    else if upper then (R i).hiM else (R i).loM
  asRow (if upper then U-(fun j => c*M j) else (fun j => c*M j)-U)

theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]

def capRow (cap : AffineCap) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool) (i : Fin 3) : Row 16 :=
  asRow (pairNormForm i-(fun j => cap.constant*signedPairForm s i (o i 0) j)-
    (fun j => cap.middle*signedPairForm s i (o i 1) j)-(fun j => cap.small*signedPairForm s i (o i 2) j))

theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]

def lpSupportRow {n : ℕ} (a : SupportCertificate n) (kind : Fin 4) : Row 16 :=
  let i := Fin.ofNat 3 kind.val
  let F (j : Fin 3) := if kind.val=3 then totalForm j else coordForm i j
  let M := if kind.val=3 then totalNormForm else rowForm i
  asRow ((fun k => a.weights 0*F 0 k)+(fun k => a.weights 1*F 1 k)+(fun k => a.weights 2*F 2 k)-M)

theorem lpSupportRow_sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ} (hn : 0<n) (hb : 1<b) (hq : 1<q)
    (hq₂ : q≤2) (hRatio : b/(b-1)=q) (hg : grid.Valid q q)
    (a : SupportCertificate n) (ha : a.Valid grid q) {p : ℝ} (hp : 1<p) (hpb : p≤b) (X : Matrix3)
    (kind : Fin 4) : (lpSupportRow a kind).eval (chartPoint p X)≤(lpSupportRow a kind).bound := by
  simp only [lpSupportRow,asRow_eval,asRow_bound]
  by_cases h : kind.val=3
  · have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (total X)
    simp only [h,if_true,dot_add,dot_sub,dot_mul_const,dot_total,dot_totalNorm,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · let i := Fin.ofNat 3 kind.val
    have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (X i)
    simp only [h,if_false,dot_add,dot_sub,dot_mul_const,dot_coord,dot_row,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    dsimp only [i] at H
    linarith only [H]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000


abbrev PositiveOrdered (p k A d : ℝ) (Y : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) : Prop :=
  OrderedChart p k A d Y o (fun _ _ => true) ∧ ∀ i,o i 0=i

abbrev SmallPairTails (rho : ℝ) (Y : Matrix3) : Prop :=
  ∀ i j : Fin 3, i≠j → pair Y i j≤rho*pair Y i i

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩

structure RectangleCap where
  domain : RatioBounds
  affine : AffineCap

def RectangleCap.Corner (C : RectangleCap) (a : ℝ) (x y : ℚ) : Prop :=
  lpNorm a ![1,(x:ℝ),(y:ℝ)]≤(C.affine.constant:ℝ)+(C.affine.middle:ℝ)*(x:ℝ)+(C.affine.small:ℝ)*(y:ℝ)

def RectangleCap.Valid (C : RectangleCap) (a : ℝ) : Prop :=
  C.domain.loM<C.domain.hiM ∧ C.domain.loS<C.domain.hiS ∧
    C.Corner a C.domain.loM C.domain.loS ∧ C.Corner a C.domain.loM C.domain.hiS ∧
      C.Corner a C.domain.hiM C.domain.loS ∧ C.Corner a C.domain.hiM C.domain.hiS

theorem RectangleCap.sound {C : RectangleCap} {p a : ℝ} (ha : 1≤a) (hpa : a≤p) (hC : C.Valid a)
    {θ : ChartParameters} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hX : ChartFacts θ p X o s) {R : RatioRanges} (hr : R.Contains X o s) (i : Fin 3)
    (he : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have B := hr i
  rw [he] at B
  apply capRow_sound C.affine i
  exact chart_rectangle_cap (c:=(C.affine.constant:ℝ)) (b:=(C.affine.middle:ℝ)) (b':=(C.affine.small:ℝ))
    ha hpa (by exact_mod_cast hC.1) (by exact_mod_cast hC.2.1)
    hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2 X o s hX.chart i hm B.1 B.2.1 B.2.2.1 B.2.2.2

structure NamedSupport (n : ℕ) where
  kind : Fin 4
  witness : SupportCertificate n

def decodeChartSupport {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (q : ℚ) (word index : ℕ) : NamedSupport n :=
  let code := word >>> (86*index)
  let weights (i : Fin 3) : ℤ := (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000
  ⟨Fin.ofNat 4 code,packedSupportCertificate grid hn q weights⟩

inductive ChartRule (numSupports numCaps : ℕ) where
  | base (r : BaseRule)
  | ratio (i : Fin 3) (small upper : Bool)
  | cap (i : Fin 3) (index : Fin numCaps)
  | support (index : Fin numSupports)
  | extra

structure ChartReplay (n ns nc : ℕ) where
  parameters : ChartParameters
  orders : Fin 3 → Fin 3 → Fin 3
  signs : Fin 3 → Fin 3 → Bool
  support : Fin ns → NamedSupport n
  caps : Fin nc → RectangleCap
  extra : Row 16

def ChartRule.row {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartRule ns nc → Row 16
  | .base r => r.row M.parameters M.orders M.signs
  | .ratio i s b => ratioRow M.orders M.signs R i s b
  | .cap i k => capRow (M.caps k).affine M.orders M.signs i
  | .support k => lpSupportRow (M.support k).witness (M.support k).kind
  | .extra => M.extra

def ChartRule.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartRule ns nc → Prop
  | .cap i k =>
    let a := R i
    let b := (M.caps k).domain
    a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS
  | _ => True

private theorem eq_ratioBounds {a b : RatioBounds}
    (h : a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS) : a=b := by
  cases a
  cases b
  simp only [RatioBounds.mk.injEq]
  exact h

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (q : ChartRule ns nc) :
    Decidable (q.Valid M R) := by
  cases q <;> unfold ChartRule.Valid <;> infer_instance

structure ChartReplayFacts {n ns nc : ℕ} (M : ChartReplay n ns nc)
    (p a : ℝ) (b q : ℚ) (grid : PowerGrid n) (X : Matrix3) : Prop where
  chart : ChartFacts M.parameters p X M.orders M.signs
  pGt : 1<p
  exponentLower : 1≤a
  exponentUpper : (1:ℚ)<b
  aLeP : a≤p
  pLeB : p≤b
  qGt : 1<q
  qLeTwo : q≤2
  conjugate : b/(b-1)=q
  gridSize : 0<n
  gridValid : grid.Valid q q
  supportValid : ∀ j, (M.support j).witness.Valid grid q
  capValid : ∀ j,(M.caps j).Valid a
  mainPos : ∀ i,0<signedPair X M.signs i (M.orders i 0)
  extraHolds : M.extra.eval (chartPoint p X)≤M.extra.bound

theorem ChartRule.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (r : ChartRule ns nc) (hv : r.Valid M R) :
    (r.row M R).eval (chartPoint p X)≤(r.row M R).bound := by
  cases r with
  | base t => exact t.sound h.chart
  | ratio i s b => exact ratioRow_sound hR p i s b
  | cap i j =>
      exact RectangleCap.sound h.exponentLower h.aLeP (h.capValid j) h.chart hR i
        (eq_ratioBounds hv) (h.mainPos i)
  | support j =>
      exact lpSupportRow_sound h.gridSize h.exponentUpper h.qGt h.qLeTwo h.conjugate
        h.gridValid (M.support j).witness (h.supportValid j) h.pGt h.pLeB X (M.support j).kind
  | extra => exact h.extraHolds

structure ReplayLeaf (ns nc : ℕ) where
  count : ℕ
  rules : Fin count → ChartRule ns nc
  multipliers : Fin count → ℚ
  lower : ℚ
  objective : Bool

def decodeBaseRule (code : ℕ) : BaseRule :=
  if code=0 then .totalCap
  else if code=1 then .totalOne
  else if code<34 then .bound (Fin.ofNat 16 ((code-2)/2)) (decide (code%2=0))
  else
    let i := Fin.ofNat 3 ((code-34)/26)
    let slot := (code-34)%26
    if slot<8 then
      (![.rowTotal i,.pairPlusRow i,.pairTotal i,.totalPair i,.reverseTriangle i false,
        .reverseTriangle i true,.pairNonneg i,.rowNonneg i] : Fin 8 → BaseRule) (Fin.ofNat 8 slot)
    else if slot<20 then
      let j := Fin.ofNat 3 ((slot-8)/4)
      let c := (slot-8)%4
      if c<2 then .entryBound i j (decide (c=0)) else .columnBound j (decide (c=2))
    else
      (![.smallestNonneg i,.smallestMiddle i,.middleLargest i,.largestLeNorm i,
        .largestGeFraction i,.fullCap i] : Fin 6 → BaseRule) (Fin.ofNat 6 (slot-20))

def decodeChartRule {ns nc : ℕ} (code : ℕ) : ChartRule ns nc :=
  if code<112 then .base (decodeBaseRule code)
  else if code<114 then .base (.sumRow (decide (code=113)))
  else if code<128 then .extra
  else if code<140 then
    let c := code-128
    .ratio (Fin.ofNat 3 (c/4)) (decide (2≤c%4)) (decide (c%2=1))
  else if code<1024 then
    let idx := (code-256)%256
    if h : idx<nc then .cap (Fin.ofNat 3 ((code-256)/256)) ⟨idx,h⟩ else .extra
  else if h : code-1024<ns then .support ⟨code-1024,h⟩ else .extra

def decodeReplayLeaf {ns nc : ℕ} (count word : ℕ) (bound : ℚ) (objective : Bool) : ReplayLeaf ns nc :=
  let code (i : Fin count) := (word >>> (52*i.val)) % (2^52)
  ⟨count,fun i => decodeChartRule (code i%4096),fun i => ((code i/4096:ℕ):ℚ)/100000000,bound,objective⟩

def ReplayLeaf.goal {n ns nc : ℕ} (M : ChartReplay n ns nc) (c : ReplayLeaf ns nc) : Row 16 :=
  if c.objective then objectiveRow M.parameters.k (-c.lower) else asRow 0 (-c.lower)

def ReplayLeaf.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (c : ReplayLeaf ns nc) : Prop :=
  (if c.objective then 3-6*M.parameters.k<c.lower else 0<c.lower) ∧
  (∀ j, (c.rules j).Valid M R ∧ 0≤c.multipliers j) ∧
  certificateBound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)≤(c.goal M).bound

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (c : ReplayLeaf ns nc) :
    Decidable (c.Valid M R) := by
  unfold ReplayLeaf.Valid
  infer_instance

theorem ReplayLeaf.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (c : ReplayLeaf ns nc) (hc : c.Valid M R) : False := by
  have hA : (M.parameters.A:ℝ)≤3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3-6*M.parameters.k<c.lower := by simpa only [ho,if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb]) (by simpa only [ReplayLeaf.goal,ho,if_true] using H)
  · have hb : 0<c.lower := by simpa only [ho,Bool.false_eq_true,if_false] using hc.1
    have hB : (0:ℝ)<c.lower := by exact_mod_cast hb
    simp only [ReplayLeaf.goal,ho,Bool.false_eq_true,if_false,asRow_eval,dot_zero,asRow_bound,Rat.cast_neg] at H
    linarith only [H,hB]

inductive ChartTree (ns nc : ℕ) where
  | split (i : Fin 3) (small : Bool) (left right : ChartTree ns nc)
  | order (i : Fin 3)
  | leaf (l : ReplayLeaf ns nc)

def ChartTree.Valid {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartTree ns nc → Prop
  | .split i s u v => u.Valid M (R.bisect i s false) ∧ v.Valid M (R.bisect i s true)
  | .order i => (R i).hiM<(R i).loS
  | .leaf l => l.Valid M R

def ChartTree.decideValid {n ns nc : ℕ} (M : ChartReplay n ns nc) (t : ChartTree ns nc)
    (R : RatioRanges) : Decidable (t.Valid M R) :=
  match t with
  | .split i s u v =>
    let _ := u.decideValid M (R.bisect i s false)
    let _ := v.decideValid M (R.bisect i s true)
    inferInstanceAs <| Decidable (u.Valid M (R.bisect i s false) ∧ v.Valid M (R.bisect i s true))
  | .order i => inferInstanceAs <| Decidable ((R i).hiM<(R i).loS)
  | .leaf l => inferInstanceAs <| Decidable (l.Valid M R)

instance {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (t : ChartTree ns nc) :
    Decidable (t.Valid M R) := t.decideValid M R

theorem ChartTree.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (t : ChartTree ns nc) (ht : t.Valid M R) : False := by
  induction t generalizing R with
  | split i s u v left right =>
    rcases R.covers_bisection hR i s with a | b
    · exact left a ht.1
    · exact right b ht.2
  | order i =>
    have hr : ((R i).hiM:ℝ)<(R i).loS := by exact_mod_cast ht
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hr (h.mainPos i))
  | leaf l => exact l.sound h hR ht

private def listBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i*(rows i).bound).sum +
    3*(List.ofFn fun j => |goal.coefficient j-(List.ofFn fun i => weights i*(rows i).coefficient j).sum|).sum

private theorem listBound_eq {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) :
    listBound rows weights goal=certificateBound rows weights 3 goal := by
  simp only [listBound,certificateBound,combined,List.sum_ofFn]

def ReplayLeaf.check {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) (l : ReplayLeaf ns nc) : Bool :=
  (if l.objective then decide (3-6*M.parameters.k<l.lower) else decide (0<l.lower)) &&
  (List.finRange l.count).all (fun j => decide ((l.rules j).Valid M R) && decide (0≤l.multipliers j)) &&
  decide (listBound (fun j => (l.rules j).row M R) l.multipliers (l.goal M)≤(l.goal M).bound)

theorem ReplayLeaf.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc} {R : RatioRanges}
    (l : ReplayLeaf ns nc) (h : l.check M R=true) : l.Valid M R := by
  simp only [ReplayLeaf.check,Bool.and_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · by_cases ho : l.objective=true
    · simp only [ho,if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho,Bool.false_eq_true,if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← listBound_eq]
    exact of_decide_eq_true h.2

def ChartTree.check {n ns nc : ℕ} (M : ChartReplay n ns nc) (R : RatioRanges) : ChartTree ns nc → Bool
  | .split i s u v => u.check M (R.bisect i s false) && v.check M (R.bisect i s true)
  | .order i => decide ((R i).hiM<(R i).loS)
  | .leaf l => l.check M R

theorem ChartTree.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {R : RatioRanges} (t : ChartTree ns nc) (ht : t.check M R=true) : t.Valid M R := by
  induction t generalizing R with
  | split i s u v left right =>
    exact ⟨left (Bool.and_eq_true_iff.mp ht).1,right (Bool.and_eq_true_iff.mp ht).2⟩
  | order i => exact of_decide_eq_true ht
  | leaf l => exact l.valid_of_check ht


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def upperPowerCheck (x a y : ℚ) : Prop :=
  if x=0 then 0≤y else
    let X := logWitnessFor x
    let Y := logWitnessFor y
    X.Valid x ∧ Y.Valid y ∧ a*(X.bounds.2:ℚ)≤(Y.bounds.1:ℚ)

private instance (x a y : ℚ) : Decidable (upperPowerCheck x a y) := by
  unfold upperPowerCheck
  split <;> infer_instance

private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2

private def lowerPowerCheck (x a y : ℚ) : Prop :=
  let X := logWitnessFor x
  let Y := logWitnessFor y
  X.Valid x ∧ Y.Valid y ∧ (Y.bounds.2:ℚ)≤a*(X.bounds.1:ℚ)

private instance (x a y : ℚ) : Decidable (lowerPowerCheck x a y) := by
  unfold lowerPowerCheck
  infer_instance

private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2

structure VertexPowerData where
  upperX : ℚ
  upperY : ℚ

def VertexPowerData.Valid (c : VertexPowerData) (p x y r : ℚ) : Prop :=
  0 < p ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 < r ∧ upperPowerCheck x p c.upperX ∧
    upperPowerCheck y p c.upperY ∧ lowerPowerCheck r p (1+c.upperX+c.upperY)

instance (c : VertexPowerData) (p x y r : ℚ) : Decidable (c.Valid p x y r) := by
  unfold VertexPowerData.Valid
  infer_instance

theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB

def RectangleCap.value (C : RectangleCap) (x y : ℚ) : ℚ :=
  C.affine.constant+C.affine.middle*x+C.affine.small*y

def RectanglePowerData.Valid (caps : Fin 4 → VertexPowerData) (C : RectangleCap) (p : ℚ) : Prop :=
  let l := C.domain.loM
  let u := C.domain.hiM
  let v := C.domain.loS
  let w := C.domain.hiS
  l<u ∧ v<w ∧ (caps 0).Valid p l v (C.value l v) ∧ (caps 1).Valid p l w (C.value l w) ∧
    (caps 2).Valid p u v (C.value u v) ∧ (caps 3).Valid p u w (C.value u w)

instance (caps : Fin 4 → VertexPowerData) (C : RectangleCap) (p : ℚ) :
    Decidable (RectanglePowerData.Valid caps C p) := by
  unfold RectanglePowerData.Valid
  infer_instance

theorem RectanglePowerData.sound {caps : Fin 4 → VertexPowerData} {C : RectangleCap} {p : ℚ}
    (h : RectanglePowerData.Valid caps C p) : C.Valid (p:ℝ) := by
  have corner {v : VertexPowerData} {x y : ℚ} (H : v.Valid p x y (C.value x y)) :
      C.Corner (p:ℝ) x y := by
    unfold RectangleCap.Corner
    have hv := VertexPowerData.sound H
    unfold RectangleCap.value at hv
    push_cast at hv
    exact hv
  exact ⟨h.1,h.2.1,corner h.2.2.1,corner h.2.2.2.1,corner h.2.2.2.2.1,corner h.2.2.2.2.2⟩


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false

theorem pilot_ordered_majorant {p a ρ α β M u v : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcorner1 : 1+ρ^a ≤ (1+α*ρ)^a)
    (hcorner2 : 1+2*ρ^a ≤ (1+(α+β)*ρ)^a)
    (hM : 0 ≤ M) (hvu : |v| ≤ |u|) (hu : |u| ≤ ρ*M) :
    (|M|^p+|u|^p+|v|^p)^(1/p) ≤ M+α*|u|+β*|v| := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let A := M-|u|/ρ
  let B := (|u|-|v|)/ρ
  let C := |v|/ρ
  have hA : 0 ≤ A := sub_nonneg.mpr ((div_le_iff₀ hρ).mpr (by simpa [mul_comm] using hu))
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr hvu) hρ.le
  have hC : 0 ≤ C := div_nonneg (abs_nonneg v) hρ.le
  let U : Fin 3 → ℝ := ![1,0,0]
  let V : Fin 3 → ℝ := ![1,ρ,0]
  let W : Fin 3 → ℝ := ![1,ρ,ρ]
  have hU : lpNorm p U = 1 := by
    simp [U,lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow hp0.ne']
  have bound (t z : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z)
      (h : 1+ρ^a+t^a ≤ (1+z)^a) : lpNorm p ![1,ρ,t] ≤ 1+z := by
    apply norm_cap_power_sum hp0 ha.le hap (by linarith) ![1,ρ,t]
    · intro i
      fin_cases i <;> simp [abs_of_nonneg hρ.le,abs_of_nonneg ht] <;> linarith
    · simpa [Fin.sum_univ_three,abs_of_nonneg hρ.le,abs_of_nonneg ht] using h
  have hV : lpNorm p V ≤ 1+α*ρ := by
    apply bound 0 (α*ρ) (by norm_num) (by norm_num) (mul_nonneg hα hρ.le)
    simpa [Real.zero_rpow ha.ne'] using hcorner1
  have hW : lpNorm p W ≤ 1+(α+β)*ρ := by
    apply bound ρ ((α+β)*ρ) hρ.le hρ1 (mul_nonneg (add_nonneg hα hβ) hρ.le)
    linarith only [hcorner2]
  have decompose : (![M,|u|,|v|] : Fin 3 → ℝ) = A • U + B • V + C • W := by
    funext i
    fin_cases i <;> simp [A,B,C,U,V,W,Pi.add_apply,smul_eq_mul] <;>
      field_simp [hρ.ne'] <;> ring
  have first : lpNorm p (A • U + B • V) ≤ A+B*(1+α*ρ) := by
    have h := lpNorm_add hp (A • U) (B • V)
    rw [lpNorm_smul hp0,lpNorm_smul hp0,abs_of_nonneg hA,abs_of_nonneg hB,hU,mul_one] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hB))
  have second : lpNorm p (A • U + B • V + C • W) ≤ A+B*(1+α*ρ)+C*(1+(α+β)*ρ) := by
    have h := lpNorm_add hp (A • U + B • V) (C • W)
    rw [lpNorm_smul hp0,abs_of_nonneg hC] at h
    exact h.trans (add_le_add first (mul_le_mul_of_nonneg_left hW hC))
  have e : lpNorm p (![M,|u|,|v|] : Fin 3 → ℝ) = (|M|^p+|u|^p+|v|^p)^(1/p) := by
    rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ (i:=0) (j:=1) (k:=2)
      (by decide) (by decide) (by decide)]
    simp
  rw [← e,decompose]
  convert second using 1
  dsimp [A,B,C]
  field_simp [hρ.ne'] <;> ring

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff4

theorem pilot_chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := pilot_ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative29d8n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216413935934, 10216413935937), (10434099996757, 10434099996760), (10653046215132, 10653046215135),
  (10873240913773, 10873240913776), (11094672694237, 11094672694240), (11317330426310, 11317330426313), (11541203237940, 11541203237943),
  (11766280505691, 11766280505694), (11992551845671, 11992551845674), (12220007104914, 12220007104917), (12448636353187, 12448636353190),
  (12678429875189, 12678429875192), (12909378163127, 12909378163130), (13141471909636, 13141471909639), (13374702001035, 13374702001038),
  (13609059510889, 13609059510892), (13844535693863, 13844535693866), (14081121979851, 14081121979854), (14318809968367, 14318809968370),
  (14557591423180, 14557591423183), (14797458267180, 14797458267183), (15038402577462, 15038402577465), (15280416580622, 15280416580625),
  (15523492648244, 15523492648247), (15767623292575, 15767623292578), (16012801162379, 16012801162382), (16259019038951, 16259019038954),
  (16506269832299, 16506269832302), (16754546577468, 16754546577471), (17003842431015, 17003842431018), (17254150667611, 17254150667614),
  (17505464676785, 17505464676788), (17757777959777, 17757777959780), (18011084126521, 18011084126524), (18265376892730, 18265376892733),
  (18520650077095, 18520650077098), (18776897598582, 18776897598585), (19034113473826, 19034113473829), (19292291814617, 19292291814620),
  (19551426825479, 19551426825482), (19811512801330, 19811512801333), (20072544125217, 20072544125220), (20334515266143, 20334515266146),
  (20597420776955, 20597420776958), (20861255292304, 20861255292307), (21126013526683, 21126013526686), (21391690272516, 21391690272519),
  (21658280398320, 21658280398323), (21925778846919, 21925778846922), (22194180633725, 22194180633728), (22463480845058, 22463480845061),
  (22733674636539, 22733674636542), (23004757231512, 23004757231515), (23276723919535, 23276723919538), (23549570054901, 23549570054904),
  (23823291055217, 23823291055220), (24097882400011, 24097882400014), (24373339629400, 24373339629403), (24649658342781, 24649658342784),
  (24926834197565, 24926834197568), (25204862907958, 25204862907961), (25483740243758, 25483740243761), (25763462029207, 25763462029210),
  (26044024141863, 26044024141866)
]

def supportGridRelative29d8n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative29d8n64[i.val]!⟩

theorem supportGridValidRelative29d8n64 : supportGridRelative29d8n64.Valid (29/21:ℚ) (29/21:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_relativeHlawka350Band2Box0100_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_0_valid : cap_relativeHlawka350Band2Box0100_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124617/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_1_valid : cap_relativeHlawka350Band2Box0100_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9984269469763/10000000000000:ℚ),(1383059/100000000:ℚ),(62283/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_2_valid : cap_relativeHlawka350Band2Box0100_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_2) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9968552257263/10000000000000:ℚ),(1382501/100000000:ℚ),(1382501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_3_valid : cap_relativeHlawka350Band2Box0100_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_3) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9984269477039/10000000000000:ℚ),(1383059/100000000:ℚ),(753533/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_4_valid : cap_relativeHlawka350Band2Box0100_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_4) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124617/100000000:ℚ),(124617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_5_valid : cap_relativeHlawka350Band2Box0100_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995110316741/2000000000000:ℚ),(164511/20000000:ℚ),(1382501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_6_valid : cap_relativeHlawka350Band2Box0100_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_6) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4992134734447/5000000000000:ℚ),(1383059/100000000:ℚ),(411/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_7_valid : cap_relativeHlawka350Band2Box0100_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_7) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(115639997/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(1996510181741/2000000000000:ℚ),(164511/20000000:ℚ),(164511/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_8_valid : cap_relativeHlawka350Band2Box0100_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_8) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4991484926719/5000000000000:ℚ),(345753/25000000:ℚ),(228583/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_9_valid : cap_relativeHlawka350Band2Box0100_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_9) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(9961566665781/10000000000000:ℚ),(410729/50000000:ℚ),(971223/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_10_valid : cap_relativeHlawka350Band2Box0100_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_10) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1990915325491/2000000000000:ℚ),(971223/50000000:ℚ),(1380661/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_11_valid : cap_relativeHlawka350Band2Box0100_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_11) (p:=(18/5:ℚ)) (caps:=![⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_12 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9984269469763/10000000000000:ℚ),(62283/50000000:ℚ),(1383059/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_12_valid : cap_relativeHlawka350Band2Box0100_12.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_12) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_13 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9961566665781/10000000000000:ℚ),(971223/50000000:ℚ),(410729/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_13_valid : cap_relativeHlawka350Band2Box0100_13.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_13) (p:=(18/5:ℚ)) (caps:=![⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_14 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(1995110316741/2000000000000:ℚ),(1382501/100000000:ℚ),(164511/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_14_valid : cap_relativeHlawka350Band2Box0100_14.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_14) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_15 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(1990915325491/2000000000000:ℚ),(1380661/100000000:ℚ),(971223/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_15_valid : cap_relativeHlawka350Band2Box0100_15.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_15) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_16 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249749293757/250000000000:ℚ),(41143/5000000:ℚ),(228583/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_16_valid : cap_relativeHlawka350Band2Box0100_16.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_16) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_17 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1993793589241/2000000000000:ℚ),(388633/20000000:ℚ),(228277/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_17_valid : cap_relativeHlawka350Band2Box0100_17.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_17) (p:=(18/5:ℚ)) (caps:=![⟨(24143741881/10000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(115639997/2500000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_18 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(1997031444241/2000000000000:ℚ),(12281/2000000:ℚ),(164511/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_18_valid : cap_relativeHlawka350Band2Box0100_18.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_18) (p:=(18/5:ℚ)) (caps:=![⟨(5608878687/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(5608878687/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(6262130271/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(6262130271/5000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka350Band2Box0100_19 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(311832704711/312500000000:ℚ),(1031061/100000000:ℚ),(164429/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka350Band2Box0100_19_valid : cap_relativeHlawka350Band2Box0100_19.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka350Band2Box0100_19) (p:=(18/5:ℚ)) (caps:=![⟨(6262130271/5000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(6262130271/5000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(5608878687/10000000000000:ℚ)⟩,⟨(24143741881/10000000000000:ℚ),(24143741881/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka350Band2Box0100 : ChartReplay 64 162 20 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative29d8n64 (by decide) (29/21:ℚ) 512758264078717738211054060153986607205249208072997901305238347603257236620567020871372362510488367137505108775511214224021901067124171439654888499634419527691549255994905745798927631126971238153468514207490586092171063637861417332954936789836589392063710680886393267291590436969424922858111388399959627497396785182961425694320312845304261379971005948559528261469420284706540849724407914702707696813378917009568925806624784563371580455624627104617770938364843071851514759641321708955854900476849238376775326787296730128271720097046255921153712164015544663330256626939232102467776349961170756490684821312056799174118715226317101182920747384378801122129335667725173429490841365290428284341671328862564998962937161816407048159079636913326174021020933049795420248006997666492531788531837338381441999906497109177948532065833306098529666538514260607177521406375814138079032927883809557529010559893931622386275704740921240702220293247352585681650151535480226111576162047409526787559719181155664392562007812662715633825407184556658165448969084686500332815457814752629514537533646000600719587560906722899901876970492011659655429531554746316444485657808784316679573578992431564765588668684127384925693149856493127864398963569906799994228373279035271075990370939908222084684788745408400640968292245777880165481427902364686182016128983236992539227187763957766363627433998066768819739413450273926821333631657208056312126905000480204761461035368462462072958371628379724080685389863260486176759158730501738117389899744697537210885884999079615980504658995921678340399096127033029873329802096725774945286152391110795527223543153147669588054682346393932521342998767068046464769954860499057895328079077133913661070864639300719074940933108678625436753703475446704870810916998478560841001688499944515566706717146477319036661626352028659248315172029873809797836698892748793773567953235299519378887872517427584435994764453107852044011066243218705727988299996931926815077654208706139650943166207209222572348519418062791203717634572377578799576863953225264500863829015295032691656599469898747158652839523589577837554964076530068687655541475545164009352676408980022751819660994490222695315989684000237259102613722544636165126353576592926617110684971264597828346223606272322166488948492625441653927188098706066238372455667739799800143888816248301461795928587178380582968636200029315000501519078430078823436829556363449271795619317670117149094639832891139647583522884629248659056183848178197920695311368195989574546597979959344598419324487391286193022843498873507928931933730594103431678003469266484967340816059106218281689442701540588794950477513749227245460784648192247115170412134202175142856592688277008459698460444091615845293598113122865342796903891876595572461607684097463594229000729633699544665077049873556015876217118183991012112236828747012911849630197286213286688384803028598953502617396218771597889337993253565874582851591133640160455914129886000553960590542449579682674791261720681096785166871198359988465762492843694216272396139970197210612863646612249135027594134061975615718879592366439143796315852080455786970750461545321383632504555501839345507305178032723476346650907030560810015611851061970306693907493731169622656458324036765698862418422723030889003579008359224721697300888104420662697940193486871092121848052718516026792772356740987317629453978675195837028473141055919508994536827715799617674296794176803114328108154812426980101173130070492605865855546630610534011165677804286857246174261038916711951558245021590522054971019959584334900598618202361737198072356439751961701669333350409911693232252122220367694477307924610800770469862623192614680406529746939590776487855143480123523781377325690948641038526171771004739020306495088080846073177866695991417494594154580602011458359314951313164288742432656423018874741600404165127926896132075105380813734400276131097454739245336773348946513124387874685888362947100146143126834133432316966143793484422743960878635476346365577108635441848980560744451489559474303576723288200603624846892515097162899569426146476992564802018311051971348110369589178449624226941332607481229034000209557224038545259619122431769906152592788925935291441824333479161977329620685972 j.val
  caps := ![cap_relativeHlawka350Band2Box0100_0,cap_relativeHlawka350Band2Box0100_1,cap_relativeHlawka350Band2Box0100_2,cap_relativeHlawka350Band2Box0100_3,cap_relativeHlawka350Band2Box0100_4,cap_relativeHlawka350Band2Box0100_5,cap_relativeHlawka350Band2Box0100_6,cap_relativeHlawka350Band2Box0100_7,cap_relativeHlawka350Band2Box0100_8,cap_relativeHlawka350Band2Box0100_9,cap_relativeHlawka350Band2Box0100_10,cap_relativeHlawka350Band2Box0100_11,cap_relativeHlawka350Band2Box0100_12,cap_relativeHlawka350Band2Box0100_13,cap_relativeHlawka350Band2Box0100_14,cap_relativeHlawka350Band2Box0100_15,cap_relativeHlawka350Band2Box0100_16,cap_relativeHlawka350Band2Box0100_17,cap_relativeHlawka350Band2Box0100_18,cap_relativeHlawka350Band2Box0100_19]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka350Band2Box0100_0 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225614046942741567806971075749631257326250576358506012490099173739443363727405165770968406492125493616541691306460446363084441386184616629741926791413909472403352229493203665083812646162096648079929234625712400638428152637392353107317574594330880 (-12167308980422697/2500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_1 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224801486871459971902178012736419206116914144177990781996286537529681470543009996329919983400243241810094287097518123777046379476824113677790187133468570792313578500978933348811132700469311297646635698307723395331002861221427851754813441663127681 (-304124228858053503/62500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_2 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225055236076948539881105226925210770362127490482717064232278894873842059234929699384231351868555627154928413521960736166203626432558398922351287471874582752034723866122222179456678880233393943655976064696204334054617731529579194195042172614115457 (-608284990107774399/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_3 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225113268640059704063147148633827768157370384586460798658911290294521951191544264366657629528931413910265016307989144998377851065639091107134047435864646369479144571563475229166044422078177329451222280150917061653183774778943562759324525569900804 (-1216586696313300213/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_4 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225353160878055413576997930186352043845048974527202290704359772043458297508198708084592725180746268236542519415261479934500598546427888511449602109281639885020650535262863649984865043329150914933721599923440273781904952173294616399368032391921924 (-1216655766207606273/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_5 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225141216997429281121337598711450973701117085696143883188102537699944371050847585177864626699238304898544757437972123842339815804769985406734693794187635529383166112180295061451148969913821809209961915620335033613567629223535859552956147406278785 (-243318947656522407/50000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_6 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4220649006930315417609453543121165224427586923756437181358815320483966409937712160372845818343954653688016843216372946479888440174975744173364855266723662569137688877660716056470522776872975968375890519865043602934338625547918735371474183351304453 (-60765062519060979/12500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_7 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225470267881532450096601224303804960316937054422942138931969657632795499603881453040126985536250783114440873167915723081796766098513733502888618006964526660841283561925202210479287497033439708039130459851634809534013828839951606150002606140883075 (-608344752148625379/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_8 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4222528866061759581989106350198748576701586712986735857193070736406551258582511784928518625979677140489760594631013943840663861571168030894022490779980891169584754053158364555740434901510068089291400090942137574678563191707479324890444625618444419 (-607921271281196781/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_9 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223171287577277307815544759035075116667253061713282624232699373468080384023717834403799141950649872492625947361089910773892428460266823705593312545977459446819475136947678964119872486358841617255792340756801521572573501032193152096493735704199297 (-608013753354760017/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_10 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4220456546154360147128081761773957171618113031020958947689769010257150557745139630512406831435437428793603191557226433505048948830075983182794848094537144534692840997895386957239579696215386475448660915007273812620841678644840072718413329501147266 (-1215245820459668319/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_11 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225470163693806896258867335370423901106905597501162373837802782225478046005991673192926384641086825732852139399486404722233460966357475222622455510365118840784745169184848837599581388592487954017320143029953859110254730446817666172626155652849793 (-1216689446906200863/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_12 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4222528761874034068244732010861188880575379809050740568584506901228769285240510364588811575989021620365741278847776559062886413563346051641749365131748417352470973824644476446250344161598095335978872018654503781740175440640775150212910117672071297 (-75990156972534627/15625000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_13 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223171157342620415634239661573094363036132887680575139077619286742416333478445953838952753473791870222279651880130051815825819927403699282602595280513424446040918389618469196895279358204645478622361616747674066221588216568845515034308113938555009 (-1216027485567600417/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_14 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225473367466366471175758472048790665694504671940211841386400808738307252016385746543166900921896473976104415374563449438300052307979850379478488646799258421548169281348250248975593206699468883110674769639973300952254518982502582684771375819632771 (-1216690369874784351/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_15 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225192998297008815327379288030458196205418243070874562539188507292628113350375633117916797999030916111227639362220536864626936482598408999797895894474933432348649630207322522882895021624694566615928577102751388079205683859380834515709153508221057 (-304152411964011261/62500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_16 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224159742576158039321687388397468637220905855380734318743555426310590881577378273972487577788198098834706297423356521546987613128695572776843183037791021868958837841137121593717512436147467677979861831808907008796553003111499000409961103864729731 (-304078031898070239/62500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_17 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224795287701791546823698363608760938461293813386474718959088381588854047950895580522112903879295392983737684119796353698882386797489986140831335186582092820134702657092417070024835643002896999359035700223545424419763514292312928648204685033369731 (-24329902332223737/5000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_18 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223863484778659969231399522332626000862253757383264662103113181542347141086831189882767094110967332004478335891253093434482364956650344335114690665412479087978072637112699293688516038582824847717948087839555768554902720446036296015482376551268613 (-48649072671577647/10000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_19 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225473237231709585135384055777044330151251130562016105666543549120223661490509588894827736925094587138226919439811078800598672277127685172827932535723825775749362316648704115159511785852940839774821732075315944891671284899790044774253187989352577 (-76043146471235463/15625000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_20 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225192894109283301580419688170315310026008330756457356579797902402284084732025594998294111584099225967912081948399624613787494871926642990458184108229928629099577626228133207867729687805762897878625683327111895211598173233107929339650191254364289 (-76038101576365257/15625000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_21 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224159638388432144922125163742023950148865478325444221457636280563349927183678643740793828214292218333607383136454523974760135355247990970057511243452396313402197281529299266923893686601059725672155403263189361751354638922916364565046296281309313 (-608156052686763537/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_22 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224795183514066061417018151263898533632244502086357117150713260655340874042878999076201105795278716237506806182314594085283331689625710158236964600175666757081654814660934127716480657074215710568772674081205882867523545532761543732954464991047809 (-7603094411102973/1562500000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_23 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223853977648706825586157083016936899580700379398882861728401754462195674256094958857651332450278677459546569486967885648953894729235954037063037176279086949133920266206845548703293385277044865435273923472802533882533155282851749066144964465062017 (-608112041478980487/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_24 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225645563729709516630856010547617711318842981263813580331166985557307116656896463590696894484222594404939695472858189271430424120499386778339273518653994948033461016344911203571032306981649554654242271039482778013636852541602812724496104003862788 (-1216739970673327737/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_25 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4220456546154360147128081761773957171618113031020958947689769010257150557745139630512406831435437428793603191557226433505048948830075983182794823003387927809570784547502278419226252332106160721250486671251491921454175864191115633367975908561248384 (-1215245817902895219/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_26 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225470163693806896258867335370423901106905597501162373837802782225478046005991673192926384641086825732852139399486404722233460966357475222622455510365118841736373843596486919128779411031617564805743532521483458436596173021852580532556446699950208 (-243337890084429231/50000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_27 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4222538737848752298956612963968512563014601356996564127706160335323512868006565657480033250895305788580141107255681788241939293202240555291744507340892185301206489697202188814444106572121590386513748951562955886291332133081077320095915968824197251 (-607922689955389047/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_28 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223176549057416035057399702325212875165892926195444586790775102930188651968026995126198638657915950680583534056698003809103127561817629681186056082643142421532665630377548250288464879730618800177434525737933849993848613814190479418268819841511555 (-1216029036587715357/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_29 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4221443099727249623848203378819438635172172701805492919749958933368811854731921611369140696225443992712136442742474529263874397406121739862336998954911397024624415330265585676071916143563527554867668601848422607782789830935501802933184242466492546 (-1215529900294840533/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_30 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225325238567617202991771495801504657024943613621216028527754447362719832458634681946361620089962846852813553150791900658889550394818324747305935955242168729122752887503459255629493512594465642247529338387459371005920797904877242125192963739746566 (-243329546135268141/50000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_31 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225103474993861151341993129491143479962458602327949840254939425654509492065324680655932108900886004690441594704707539824254858766455843379025535256955481905646692239089385544478164188542126835152369633075343803370273701143229796731074532461117702 (-7603649204910183/1562500000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_32 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4222198408643361572643184586906772728072620092011203821607924435592872411989145145839288921935350331452162003930598286940126793887458087665615987364700676156658633652417400697740658675027776959392450250729838349319496062954540484678459777161990272 (-243149476034081691/50000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_33 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223426834021031201471298152875057202197699320420456050729600135507112397377263403292574354756698570799350561935768674987009324865896777049623704357306549575614913997576065050288745681299040709159510008685497999548553239288919870729717357437911299 (-152012636511767043/31250000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_34 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224061988442694369313148313262950676617256384618921490205719293098648091347559441502919436850035550935819066919023239828948242875694564680802536712300177531683780372398610411679046329837175850926264609706977300483798233344915152120475163849261315 (-1216283989800455967/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_35 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225499492538539167772885977684664404225880518250965239574987322831012119113122144690083658528134112862286681082179801555729114483360096836137662121799667229608707793066517541147148420936965328781000711942471035536875461643783732853263123508338819 (-243339580176679077/50000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_36 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225205813387247703900929049228315933313909958703418314915179716265410095717426303035316097801188771788965493760112417626352353515549128660280372670230697582719445467055157154850399339247382403783286798686687936394504347536364914681392185412440195 (-121661335870187907/25000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_37 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224232856312537447580049384721832402720362072095088956317815859611625073093486684054113306387163523245265874993529755732801719188500841729292317959220384750357589444900255552033618963133493721342403189285831563554502206128911031682500518597730432 (-608166588811503363/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_38 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224866187449003429521837140379985053178705799568359969702862198821876421055236924976354374980001562068428575939919033132328310151087393353886290601312514047166640371894027281670176395075224971512489613466385861171706217847941824057223598423617664 (-608257773497181531/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_39 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4223919199164878366620768062273096673486208596679755728478532863886019544826790634799999990619087438811707539121176953727140078269932534854155287563473600901645840061158972220661754741548307914492965678702608172170679808584378699602509578163765376 (-1216242873985153713/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_40 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225371523964676636462657115799859120209124909583554359804942422125956099250823102371522053680076983484400449457599109657999856196989310070238902041731530999729323355478608898201275787740598229543975601008935852940242376513370276272923267037004040 (-24333220935550773/5000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_41 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225556613459052233481314936166918703057654061131121628976756106845536442599237233353818937972714768013553975338878648620246210538990263245531276175088625992602393597457352727332703446150404083043971993504561653566383468890637986340872603905687816 (-60835717887362901/12500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_42 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225559035823670472605814630207627440295261672868253858560544308993952225822736445298391244669206530390438029918459313450755024353815714777718893678644998955672028717974248996508856059515294260759260188569252036727711100393442431786045876268302600 (-60835753642153389/12500000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_43 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4220705242255161093422356584384847155586415423979609375600780293445379179183627001450816467329228231120456260312348336734861092247203363600039975050772592330833681048794062402595942515085254387949565634110921269946782521291048778514399989867884674 (-7595733982880283/1562500000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_44 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4222404648246016036148303749881652590174775993924481033105019716109283692566176155622160402664890619558693880999607943818353376051670310772779946035804691784658784881877287023794150358054010575155394324259820887004795368097298644956026576247332992 (-121580677230827307/25000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_45 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225629206256803382440353946891331013684476494818753645463677333086976877031723877548861909355160412561004319538479205316359038770342218941508220616008861358971436788508815828668831695279915572547693987188859950394068312017375340236934354122440963 (-608367625024997397/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_46 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224897365625864089381389198608798284740272113553393304603747317922048734926568640024276717023985681447556318303465173434913701124151197455078568745258255398255608555450038729527871070359008356697653090340358376340768814237705749122475435447156995 (-608262261951675759/125000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_47 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4225539735047519076664822337749123363650856385848898993366500918328789777172207915871069858018860110357955766399897121612013957333024073466875723257818047783895912522554273119548897568423894593692424449102084367819313183867980520615286090309173507 (-1216709491520631213/250000000000000000:ℚ) true)
private def leaf_relativeHlawka350Band2Box0100_48 : ReplayLeaf 162 20 := (decodeReplayLeaf 16 4224405182810537180395335298130317037591844665367695297665885575485987378549836052173830088181710229037614111066265447020782907178243173007574968172147642767465716918628300919712938096462680430074762505181167865855952543151669452758266944084115715 (-608191411409528781/125000000000000000:ℚ) true)

private def tree_relativeHlawka350Band2Box0100 : ChartTree 162 20 :=
  .split 2 false
    (.leaf leaf_relativeHlawka350Band2Box0100_0)
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka350Band2Box0100_1)
          (.leaf leaf_relativeHlawka350Band2Box0100_2))
        (.split 2 true
          (.leaf leaf_relativeHlawka350Band2Box0100_3)
          (.leaf leaf_relativeHlawka350Band2Box0100_4)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka350Band2Box0100_5)
          (.split 2 true
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.leaf leaf_relativeHlawka350Band2Box0100_6)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka350Band2Box0100_7)
                    (.leaf leaf_relativeHlawka350Band2Box0100_8)))
                (.leaf leaf_relativeHlawka350Band2Box0100_9))
              (.split 1 false
                (.split 2 true
                  (.leaf leaf_relativeHlawka350Band2Box0100_10)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka350Band2Box0100_11)
                    (.leaf leaf_relativeHlawka350Band2Box0100_12)))
                (.leaf leaf_relativeHlawka350Band2Box0100_13)))
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_relativeHlawka350Band2Box0100_14)
                      (.leaf leaf_relativeHlawka350Band2Box0100_15))
                    (.leaf leaf_relativeHlawka350Band2Box0100_16))
                  (.leaf leaf_relativeHlawka350Band2Box0100_17))
                (.leaf leaf_relativeHlawka350Band2Box0100_18))
              (.split 2 true
                (.split 1 true
                  (.split 1 false
                    (.split 2 false
                      (.leaf leaf_relativeHlawka350Band2Box0100_19)
                      (.leaf leaf_relativeHlawka350Band2Box0100_20))
                    (.leaf leaf_relativeHlawka350Band2Box0100_21))
                  (.leaf leaf_relativeHlawka350Band2Box0100_22))
                (.leaf leaf_relativeHlawka350Band2Box0100_23)))))
        (.split 1 true
          (.leaf leaf_relativeHlawka350Band2Box0100_24)
          (.split 2 true
            (.split 0 true
              (.split 1 true
                (.split 2 true
                  (.leaf leaf_relativeHlawka350Band2Box0100_25)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka350Band2Box0100_26)
                    (.leaf leaf_relativeHlawka350Band2Box0100_27)))
                (.leaf leaf_relativeHlawka350Band2Box0100_28))
              (.split 1 false
                (.split 2 true
                  (.leaf leaf_relativeHlawka350Band2Box0100_29)
                  (.split 1 true
                    (.split 0 false
                      (.split 2 false
                        (.leaf leaf_relativeHlawka350Band2Box0100_30)
                        (.leaf leaf_relativeHlawka350Band2Box0100_31))
                      (.leaf leaf_relativeHlawka350Band2Box0100_32))
                    (.leaf leaf_relativeHlawka350Band2Box0100_33)))
                (.leaf leaf_relativeHlawka350Band2Box0100_34)))
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_relativeHlawka350Band2Box0100_35)
                      (.leaf leaf_relativeHlawka350Band2Box0100_36))
                    (.leaf leaf_relativeHlawka350Band2Box0100_37))
                  (.leaf leaf_relativeHlawka350Band2Box0100_38))
                (.leaf leaf_relativeHlawka350Band2Box0100_39))
              (.split 2 true
                (.split 1 false
                  (.split 1 true
                    (.split 2 false
                      (.split 0 false
                        (.split 0 true
                          (.split 2 false
                            (.leaf leaf_relativeHlawka350Band2Box0100_40)
                            (.split 1 false
                              (.leaf leaf_relativeHlawka350Band2Box0100_41)
                              (.leaf leaf_relativeHlawka350Band2Box0100_42)))
                          (.leaf leaf_relativeHlawka350Band2Box0100_43))
                        (.leaf leaf_relativeHlawka350Band2Box0100_44))
                      (.leaf leaf_relativeHlawka350Band2Box0100_45))
                    (.leaf leaf_relativeHlawka350Band2Box0100_46))
                  (.leaf leaf_relativeHlawka350Band2Box0100_47))
                (.leaf leaf_relativeHlawka350Band2Box0100_48)))))))

private def supportIndex_relativeHlawka350Band2Box0100 {n : ℕ} (start : ℕ) (h : start+n≤162)
    (j : Fin n) : Fin 162 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka350Band2Box0100_through64 : ∀ j : Fin 64, ((model_relativeHlawka350Band2Box0100.support (supportIndex_relativeHlawka350Band2Box0100 0 (by decide) j)).witness).Valid supportGridRelative29d8n64 (29/21:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band2Box0100_through128 : ∀ j : Fin 64, ((model_relativeHlawka350Band2Box0100.support (supportIndex_relativeHlawka350Band2Box0100 64 (by decide) j)).witness).Valid supportGridRelative29d8n64 (29/21:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band2Box0100_through162 : ∀ j : Fin 34, ((model_relativeHlawka350Band2Box0100.support (supportIndex_relativeHlawka350Band2Box0100 128 (by decide) j)).witness).Valid supportGridRelative29d8n64 (29/21:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka350Band2Box0100 : ∀ j, ((model_relativeHlawka350Band2Box0100.support j).witness).Valid supportGridRelative29d8n64 (29/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band2Box0100 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka350Band2Box0100_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band2Box0100 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka350Band2Box0100_through128 a
    rwa [hEq] at hValid
  by_cases ht162 : j.val<162
  · let a : Fin 34 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka350Band2Box0100 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka350Band2Box0100_through162 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka350Band2Box0100_0_valid : leaf_relativeHlawka350Band2Box0100_0.Valid model_relativeHlawka350Band2Box0100 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka350Band2Box0100_0 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_1_valid : leaf_relativeHlawka350Band2Box0100_1.Valid model_relativeHlawka350Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka350Band2Box0100_1 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_2_valid : leaf_relativeHlawka350Band2Box0100_2.Valid model_relativeHlawka350Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka350Band2Box0100_2 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_3_valid : leaf_relativeHlawka350Band2Box0100_3.Valid model_relativeHlawka350Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka350Band2Box0100_3 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_4_valid : leaf_relativeHlawka350Band2Box0100_4.Valid model_relativeHlawka350Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka350Band2Box0100_4 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_5_valid : leaf_relativeHlawka350Band2Box0100_5.Valid model_relativeHlawka350Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka350Band2Box0100_5 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_6_valid : leaf_relativeHlawka350Band2Box0100_6.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka350Band2Box0100_6 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_7_valid : leaf_relativeHlawka350Band2Box0100_7.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka350Band2Box0100_7 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_8_valid : leaf_relativeHlawka350Band2Box0100_8.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_8 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_9_valid : leaf_relativeHlawka350Band2Box0100_9.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_9 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_10_valid : leaf_relativeHlawka350Band2Box0100_10.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka350Band2Box0100_10 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_11_valid : leaf_relativeHlawka350Band2Box0100_11.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka350Band2Box0100_11 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_12_valid : leaf_relativeHlawka350Band2Box0100_12.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_12 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_13_valid : leaf_relativeHlawka350Band2Box0100_13.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_13 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_14_valid : leaf_relativeHlawka350Band2Box0100_14.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka350Band2Box0100_14 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_15_valid : leaf_relativeHlawka350Band2Box0100_15.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka350Band2Box0100_15 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_16_valid : leaf_relativeHlawka350Band2Box0100_16.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_16 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_17_valid : leaf_relativeHlawka350Band2Box0100_17.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_17 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_18_valid : leaf_relativeHlawka350Band2Box0100_18.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka350Band2Box0100_18 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_19_valid : leaf_relativeHlawka350Band2Box0100_19.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka350Band2Box0100_19 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_20_valid : leaf_relativeHlawka350Band2Box0100_20.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka350Band2Box0100_20 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_21_valid : leaf_relativeHlawka350Band2Box0100_21.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_21 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_22_valid : leaf_relativeHlawka350Band2Box0100_22.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_22 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_23_valid : leaf_relativeHlawka350Band2Box0100_23.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka350Band2Box0100_23 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_24_valid : leaf_relativeHlawka350Band2Box0100_24.Valid model_relativeHlawka350Band2Box0100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka350Band2Box0100_24 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_25_valid : leaf_relativeHlawka350Band2Box0100_25.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka350Band2Box0100_25 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_26_valid : leaf_relativeHlawka350Band2Box0100_26.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka350Band2Box0100_26 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_27_valid : leaf_relativeHlawka350Band2Box0100_27.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_27 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_28_valid : leaf_relativeHlawka350Band2Box0100_28.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_28 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_29_valid : leaf_relativeHlawka350Band2Box0100_29.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka350Band2Box0100_29 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_30_valid : leaf_relativeHlawka350Band2Box0100_30.Valid model_relativeHlawka350Band2Box0100 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka350Band2Box0100_30 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_31_valid : leaf_relativeHlawka350Band2Box0100_31.Valid model_relativeHlawka350Band2Box0100 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka350Band2Box0100_31 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_32_valid : leaf_relativeHlawka350Band2Box0100_32.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka350Band2Box0100_32 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_33_valid : leaf_relativeHlawka350Band2Box0100_33.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_33 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_34_valid : leaf_relativeHlawka350Band2Box0100_34.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_34 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_35_valid : leaf_relativeHlawka350Band2Box0100_35.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka350Band2Box0100_35 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_36_valid : leaf_relativeHlawka350Band2Box0100_36.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka350Band2Box0100_36 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_37_valid : leaf_relativeHlawka350Band2Box0100_37.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_37 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_38_valid : leaf_relativeHlawka350Band2Box0100_38.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_38 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_39_valid : leaf_relativeHlawka350Band2Box0100_39.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka350Band2Box0100_39 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_40_valid : leaf_relativeHlawka350Band2Box0100_40.Valid model_relativeHlawka350Band2Box0100 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka350Band2Box0100_40 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_41_valid : leaf_relativeHlawka350Band2Box0100_41.Valid model_relativeHlawka350Band2Box0100 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka350Band2Box0100_41 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_42_valid : leaf_relativeHlawka350Band2Box0100_42.Valid model_relativeHlawka350Band2Box0100 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_42 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_43_valid : leaf_relativeHlawka350Band2Box0100_43.Valid model_relativeHlawka350Band2Box0100 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka350Band2Box0100_43 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_44_valid : leaf_relativeHlawka350Band2Box0100_44.Valid model_relativeHlawka350Band2Box0100 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka350Band2Box0100_44 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_45_valid : leaf_relativeHlawka350Band2Box0100_45.Valid model_relativeHlawka350Band2Box0100 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka350Band2Box0100_45 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_46_valid : leaf_relativeHlawka350Band2Box0100_46.Valid model_relativeHlawka350Band2Box0100 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka350Band2Box0100_46 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_47_valid : leaf_relativeHlawka350Band2Box0100_47.Valid model_relativeHlawka350Band2Box0100 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka350Band2Box0100_47 (by decide +kernel)
private theorem leaf_relativeHlawka350Band2Box0100_48_valid : leaf_relativeHlawka350Band2Box0100_48.Valid model_relativeHlawka350Band2Box0100 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka350Band2Box0100) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka350Band2Box0100_48 (by decide +kernel)

private theorem valid_relativeHlawka350Band2Box0100 : tree_relativeHlawka350Band2Box0100.Valid model_relativeHlawka350Band2Box0100 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka350Band2Box0100_0_valid,⟨⟨⟨leaf_relativeHlawka350Band2Box0100_1_valid,leaf_relativeHlawka350Band2Box0100_2_valid⟩,⟨leaf_relativeHlawka350Band2Box0100_3_valid,leaf_relativeHlawka350Band2Box0100_4_valid⟩⟩,⟨⟨leaf_relativeHlawka350Band2Box0100_5_valid,⟨⟨⟨⟨leaf_relativeHlawka350Band2Box0100_6_valid,⟨leaf_relativeHlawka350Band2Box0100_7_valid,leaf_relativeHlawka350Band2Box0100_8_valid⟩⟩,leaf_relativeHlawka350Band2Box0100_9_valid⟩,⟨⟨leaf_relativeHlawka350Band2Box0100_10_valid,⟨leaf_relativeHlawka350Band2Box0100_11_valid,leaf_relativeHlawka350Band2Box0100_12_valid⟩⟩,leaf_relativeHlawka350Band2Box0100_13_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka350Band2Box0100_14_valid,leaf_relativeHlawka350Band2Box0100_15_valid⟩,leaf_relativeHlawka350Band2Box0100_16_valid⟩,leaf_relativeHlawka350Band2Box0100_17_valid⟩,leaf_relativeHlawka350Band2Box0100_18_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka350Band2Box0100_19_valid,leaf_relativeHlawka350Band2Box0100_20_valid⟩,leaf_relativeHlawka350Band2Box0100_21_valid⟩,leaf_relativeHlawka350Band2Box0100_22_valid⟩,leaf_relativeHlawka350Band2Box0100_23_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka350Band2Box0100_24_valid,⟨⟨⟨⟨leaf_relativeHlawka350Band2Box0100_25_valid,⟨leaf_relativeHlawka350Band2Box0100_26_valid,leaf_relativeHlawka350Band2Box0100_27_valid⟩⟩,leaf_relativeHlawka350Band2Box0100_28_valid⟩,⟨⟨leaf_relativeHlawka350Band2Box0100_29_valid,⟨⟨⟨leaf_relativeHlawka350Band2Box0100_30_valid,leaf_relativeHlawka350Band2Box0100_31_valid⟩,leaf_relativeHlawka350Band2Box0100_32_valid⟩,leaf_relativeHlawka350Band2Box0100_33_valid⟩⟩,leaf_relativeHlawka350Band2Box0100_34_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka350Band2Box0100_35_valid,leaf_relativeHlawka350Band2Box0100_36_valid⟩,leaf_relativeHlawka350Band2Box0100_37_valid⟩,leaf_relativeHlawka350Band2Box0100_38_valid⟩,leaf_relativeHlawka350Band2Box0100_39_valid⟩,⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka350Band2Box0100_40_valid,⟨leaf_relativeHlawka350Band2Box0100_41_valid,leaf_relativeHlawka350Band2Box0100_42_valid⟩⟩,leaf_relativeHlawka350Band2Box0100_43_valid⟩,leaf_relativeHlawka350Band2Box0100_44_valid⟩,leaf_relativeHlawka350Band2Box0100_45_valid⟩,leaf_relativeHlawka350Band2Box0100_46_valid⟩,leaf_relativeHlawka350Band2Box0100_47_valid⟩,leaf_relativeHlawka350Band2Box0100_48_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka350Band2Box0100 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(29/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka350Band2Box0100.orders model_relativeHlawka350Band2Box0100.signs := by
    simpa only [model_relativeHlawka350Band2Box0100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka350Band2Box0100.orders model_relativeHlawka350Band2Box0100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka350Band2Box0100.orders model_relativeHlawka350Band2Box0100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka350Band2Box0100.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka350Band2Box0100_0_valid
    · exact cap_relativeHlawka350Band2Box0100_1_valid
    · exact cap_relativeHlawka350Band2Box0100_2_valid
    · exact cap_relativeHlawka350Band2Box0100_3_valid
    · exact cap_relativeHlawka350Band2Box0100_4_valid
    · exact cap_relativeHlawka350Band2Box0100_5_valid
    · exact cap_relativeHlawka350Band2Box0100_6_valid
    · exact cap_relativeHlawka350Band2Box0100_7_valid
    · exact cap_relativeHlawka350Band2Box0100_8_valid
    · exact cap_relativeHlawka350Band2Box0100_9_valid
    · exact cap_relativeHlawka350Band2Box0100_10_valid
    · exact cap_relativeHlawka350Band2Box0100_11_valid
    · exact cap_relativeHlawka350Band2Box0100_12_valid
    · exact cap_relativeHlawka350Band2Box0100_13_valid
    · exact cap_relativeHlawka350Band2Box0100_14_valid
    · exact cap_relativeHlawka350Band2Box0100_15_valid
    · exact cap_relativeHlawka350Band2Box0100_16_valid
    · exact cap_relativeHlawka350Band2Box0100_17_valid
    · exact cap_relativeHlawka350Band2Box0100_18_valid
    · exact cap_relativeHlawka350Band2Box0100_19_valid
  have hExtra : model_relativeHlawka350Band2Box0100.extra.eval (chartPoint p X)≤model_relativeHlawka350Band2Box0100.extra.bound := by
    simp only [model_relativeHlawka350Band2Box0100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka350Band2Box0100.signs i (model_relativeHlawka350Band2Box0100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka350Band2Box0100 p (18/5 : ℝ) (29/8:ℚ) (29/21:ℚ) supportGridRelative29d8n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative29d8n64,support_relativeHlawka350Band2Box0100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka350Band2Box0100 valid_relativeHlawka350Band2Box0100
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(29/8 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka350Band2Box0100 p ha hb X h he ht

#print axioms solution
