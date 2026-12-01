-- Prove2me | Definitions.hex_3d.hex_cc.Def_CollatzR49ClockCompilerProbe
-- name    : CollatzR49ClockCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T16:19:09.366523+00:00
-- url     : https://prove2.me/theorems/3dcce124-0504-5271-9173-0b31cb67c959
-- title:
--   Two-sided strict run clocks and finite tent bound
-- statement:
--   The forward and reverse strict clock inequalities give the signed finite sum. Two geometric tails bound the associated finite exponential tent.
-- source:
--   https://github.com/xiangyazi24/ask-gpt-git/blob/58cea9c9c8007840513ae19ad8da570b68dde6bc/drops/Q17066-a0b17e84.md

import Definitions.hex_1d.hex_59.Def_CollatzR49NativeEnvelopeCompilerProbe
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

open scoped BigOperators

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem r49_log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem r49_log2_three_pos : 0 < log2 3 := by
  unfold log2
  exact div_pos (Real.log_pos (by norm_num)) r49_log_two_pos

theorem r49_alpha_pos : 0 < alpha := by
  have h := Real.log_lt_log
    (by positivity : (0:ℝ) < (2:ℝ)^11)
    (by norm_num : (2:ℝ)^11 < (3:ℝ)^7)
  have hh : (11:ℝ)*Real.log 2 < 7*Real.log 3 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  unfold alpha log2
  rw [← mul_div_assoc]
  exact sub_pos.mpr ((lt_div_iff₀ r49_log_two_pos).2 hh)

theorem r49_beta_pos : 0 < beta := by
  have h := Real.log_lt_log
    (by positivity : (0:ℝ) < (3:ℝ)^10)
    (by norm_num : (3:ℝ)^10 < (2:ℝ)^16)
  have hh : (10:ℝ)*Real.log 3 < 16*Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  unfold beta log2
  rw [← mul_div_assoc]
  exact sub_pos.mpr ((div_lt_iff₀ r49_log_two_pos).2 hh)

theorem r49_rhoU_eq : rhoU = 1 + alpha/11 := by
  unfold rhoU alpha
  ring

theorem r49_rhoU_gt_one : 1 < rhoU := by
  rw [r49_rhoU_eq]
  linarith only [div_pos r49_alpha_pos (by norm_num : (0:ℝ)<11)]

theorem r49_rhoV_gt_one : 1 < rhoV := by
  unfold rhoV
  apply (lt_div_iff₀ (mul_pos (by norm_num) r49_log2_three_pos)).2
  have hb : 0 < 16 - 10*log2 3 := r49_beta_pos
  linarith only [hb]

theorem r49_rhoU_pos : 0 < rhoU :=
  zero_lt_one.trans r49_rhoU_gt_one

theorem r49_rhoV_pos : 0 < rhoV :=
  zero_lt_one.trans r49_rhoV_gt_one

theorem r49_rhoV_cancel : rhoV * (1-beta/16) = 1 := by
  have hL := ne_of_gt r49_log2_three_pos
  unfold rhoV beta
  field_simp [hL] <;> ring

theorem r49_rhoV_inv : rhoV⁻¹ = 1-beta/16 := by
  rw [← one_div]
  apply (div_eq_iff (ne_of_gt r49_rhoV_pos)).2
  rw [mul_comm, r49_rhoV_cancel]

theorem r49_clock_step {a c p q M : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hrec : q = max 0 (p+alpha*a-beta*c))
    (hS : 11*a-p ≤ M)
    (hT : 16*c-alpha*a-p ≤ M) :
    M+q ≤ rhoU*(M+p) ∧
    M+p+alpha*a ≤ rhoU*(M+p) ∧
    M+p ≤ rhoV*(M+q) ∧
    M+p+alpha*a ≤ rhoV*(M+q) := by
  have haa : 0 ≤ alpha*a := mul_nonneg r49_alpha_pos.le ha
  have hbc : 0 ≤ beta*c := mul_nonneg r49_beta_pos.le hc
  have hqa : q ≤ p+alpha*a := by
    rw [hrec]
    exact max_le (add_nonneg hp haa) (sub_le_self _ hbc)
  have hql : p+alpha*a-beta*c ≤ q := by
    rw [hrec]
    exact le_max_right _ _
  have h11 : 11*a ≤ M+p := by linarith only [hS]
  have h16 : 16*c ≤ M+p+alpha*a := by linarith only [hT]
  have hscaledA : alpha*a ≤ (alpha/11)*(M+p) := by
    calc
      alpha*a = (alpha/11)*(11*a) := by ring
      _ ≤ (alpha/11)*(M+p) :=
        mul_le_mul_of_nonneg_left h11
          (div_nonneg r49_alpha_pos.le (by norm_num))
  have hforwardT : M+p+alpha*a ≤ rhoU*(M+p) := by
    calc
      M+p+alpha*a ≤ (M+p)+(alpha/11)*(M+p) :=
        add_le_add (le_refl (M + p)) hscaledA
      _ = rhoU*(M+p) := by rw [r49_rhoU_eq] <;> ring
  have hforwardW : M+q ≤ rhoU*(M+p) :=
    (show M+q ≤ M+p+alpha*a by linarith only [hqa]).trans
      hforwardT
  have hscaledC : beta*c ≤ (beta/16)*(M+p+alpha*a) := by
    calc
      beta*c = (beta/16)*(16*c) := by ring
      _ ≤ (beta/16)*(M+p+alpha*a) :=
        mul_le_mul_of_nonneg_left h16
          (div_nonneg r49_beta_pos.le (by norm_num))
  have hpre : (1-beta/16)*(M+p+alpha*a) ≤ M+q := by
    calc
      (1-beta/16)*(M+p+alpha*a) =
          (M+p+alpha*a)-(beta/16)*(M+p+alpha*a) := by ring
      _ ≤ (M+p+alpha*a)-beta*c :=
        sub_le_sub_left hscaledC _
      _ ≤ M+q := by linarith only [hql]
  have hreverseT : M+p+alpha*a ≤ rhoV*(M+q) := by
    calc
      M+p+alpha*a = rhoV*((1-beta/16)*(M+p+alpha*a)) := by
        rw [← mul_assoc, r49_rhoV_cancel, one_mul]
      _ ≤ rhoV*(M+q) :=
        mul_le_mul_of_nonneg_left hpre r49_rhoV_pos.le
  have hreverseW : M+p ≤ rhoV*(M+q) :=
    (show M+p ≤ M+p+alpha*a by linarith only [haa]).trans
      hreverseT
  exact ⟨hforwardW, hforwardT, hreverseW, hreverseT⟩

theorem r49_mul_min (M x y : ℝ) (hM : 0 ≤ M) :
    min (M*x) (M*y) = M*min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h hM),
      min_eq_left h]
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h hM),
      min_eq_right h]

-- Slightly more general helper: the estimate also holds for r=0.
theorem r49_two_sided_clock_core {r : ℕ}
    {A C P : ℕ → ℝ} {M : ℝ}
    (hM : 0 < M) (hA : ∀ i < r, 0 ≤ A i) (hC : ∀ i < r, 0 ≤ C i)
    (hP : ∀ i ≤ r, 0 ≤ P i) (hends : P 0 = 0 ∧ P r = 0)
    (hrec : ∀ i < r, P (i+1) = max 0 (P i + alpha*A i - beta*C i))
    (hS : ∀ i < r, 11*A i - P i ≤ M)
    (hT : ∀ i < r, 16*C i - alpha*A i - P i ≤ M) :
    (∑ i ∈ Finset.range r, (11*A i + 16*C i)) ≤
      M * (∑ i ∈ Finset.range r,
        (min (rhoU^i) (rhoV^(r-i)) +
         min (rhoU^(i+1)) (rhoV^(r-i)))) := by
  have hstep (i : ℕ) (hi : i < r) :
      M+P (i+1) ≤ rhoU*(M+P i) ∧
      M+P i+alpha*A i ≤ rhoU*(M+P i) ∧
      M+P i ≤ rhoV*(M+P (i+1)) ∧
      M+P i+alpha*A i ≤ rhoV*(M+P (i+1)) :=
    r49_clock_step (hA i hi) (hC i hi) (hP i hi.le)
      (hrec i hi) (hS i hi) (hT i hi)
  have hf : ∀ i ≤ r, M+P i ≤ M*rhoU^i := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [hends.1]
    | succ i ih =>
      intro hi
      have hi' : i < r := by omega
      calc
        M+P (i+1) ≤ rhoU*(M+P i) := (hstep i hi').1
        _ ≤ rhoU*(M*rhoU^i) :=
          mul_le_mul_of_nonneg_left (ih hi'.le) r49_rhoU_pos.le
        _ = M*rhoU^(i+1) := by rw [pow_succ] <;> ring
  have hbaux : ∀ k ≤ r, M+P (r-k) ≤ M*rhoV^k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hends.2]
    | succ k ih =>
      intro hk
      let j := r-(k+1)
      have hj : j < r := by dsimp [j]; omega
      have hidx : j+1 = r-k := by dsimp [j]; omega
      calc
        M+P (r-(k+1)) = M+P j := rfl
        _ ≤ rhoV*(M+P (j+1)) := (hstep j hj).2.2.1
        _ = rhoV*(M+P (r-k)) := by rw [hidx]
        _ ≤ rhoV*(M*rhoV^k) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) r49_rhoV_pos.le
        _ = M*rhoV^(k+1) := by rw [pow_succ] <;> ring
  have hb (i : ℕ) (hi : i ≤ r) :
      M+P i ≤ M*rhoV^(r-i) := by
    have hh := hbaux (r-i) (by omega)
    have he : r-(r-i) = i := by omega
    simpa only [he] using hh
  have hpeakF (i : ℕ) (hi : i < r) :
      M+P i+alpha*A i ≤ M*rhoU^(i+1) := by
    calc
      M+P i+alpha*A i ≤ rhoU*(M+P i) := (hstep i hi).2.1
      _ ≤ rhoU*(M*rhoU^i) :=
        mul_le_mul_of_nonneg_left (hf i hi.le) r49_rhoU_pos.le
      _ = M*rhoU^(i+1) := by rw [pow_succ] <;> ring
  have hpeakB (i : ℕ) (hi : i < r) :
      M+P i+alpha*A i ≤ M*rhoV^(r-i) := by
    have hi' : i+1 ≤ r := by omega
    have he : (r-(i+1))+1 = r-i := by omega
    calc
      M+P i+alpha*A i ≤ rhoV*(M+P (i+1)) := (hstep i hi).2.2.2
      _ ≤ rhoV*(M*rhoV^(r-(i+1))) :=
        mul_le_mul_of_nonneg_left (hb (i+1) hi') r49_rhoV_pos.le
      _ = M*rhoV^((r-(i+1))+1) := by rw [pow_succ] <;> ring
      _ = M*rhoV^(r-i) := by rw [he]
  calc
    (∑ i ∈ Finset.range r, (11*A i+16*C i)) ≤
        ∑ i ∈ Finset.range r,
          M*(min (rhoU^i) (rhoV^(r-i)) +
             min (rhoU^(i+1)) (rhoV^(r-i))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      have hw := le_min (hf i hir.le) (hb i hir.le)
      have ht := le_min (hpeakF i hir) (hpeakB i hir)
      rw [r49_mul_min M _ _ hM.le] at hw
      rw [r49_mul_min M _ _ hM.le] at ht
      have hs' : 11*A i ≤ M+P i := by linarith only [hS i hir]
      have ht' : 16*C i ≤ M+P i+alpha*A i := by
        linarith only [hT i hir]
      calc
        11*A i+16*C i ≤
            M*min (rhoU^i) (rhoV^(r-i)) +
              M*min (rhoU^(i+1)) (rhoV^(r-i)) :=
          add_le_add (hs'.trans hw) (ht'.trans ht)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum _ _ _).symm

-- EXACT signed statement, retaining every original premise.
theorem two_sided_clock {r : ℕ} (hr : 0 < r) {A C P : ℕ → ℝ} {M : ℝ}
    (hM : 0 < M) (hA : ∀ i < r, 0 ≤ A i) (hC : ∀ i < r, 0 ≤ C i)
    (hP : ∀ i ≤ r, 0 ≤ P i) (hends : P 0 = 0 ∧ P r = 0)
    (hrec : ∀ i < r, P (i+1) = max 0 (P i + alpha*A i - beta*C i))
    (hS : ∀ i < r, 11*A i - P i ≤ M)
    (hT : ∀ i < r, 16*C i - alpha*A i - P i ≤ M) :
    (∑ i ∈ Finset.range r, (11*A i + 16*C i)) ≤
      M * (∑ i ∈ Finset.range r,
        (min (rhoU^i) (rhoV^(r-i)) +
         min (rhoU^(i+1)) (rhoV^(r-i)))) := by
  cases r with
  | zero => omega
  | succ r =>
    exact r49_two_sided_clock_core hM hA hC hP hends hrec hS hT

theorem r49_geometric_tail {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, q^j) ≤ (1-q)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hq1)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq0 n)

theorem r49_scaled_exp_tail (w B : ℝ) (hw : 0 < w) (hB : 0 ≤ B)
    (n : ℕ) :
    (∑ j ∈ Finset.range n, B*(Real.exp (-w))^j) ≤
      B*(1-Real.exp (-w))⁻¹ := by
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hB
  exact r49_geometric_tail (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)) n

theorem tent_sum_le (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1),
      min (Real.exp (u * (i : ℝ))) (Real.exp (v * ((n : ℝ) - (i : ℝ))))) ≤
    ((1 - Real.exp (-u))⁻¹ + (1 - Real.exp (-v))⁻¹) *
      Real.exp ((u*v/(u+v)) * (n : ℝ)) := by
  let x : ℝ := v*(n:ℝ)/(u+v)
  let H : ℝ := (u*v/(u+v))*(n:ℝ)
  let B : ℝ := Real.exp H
  let F : ℕ → ℝ := fun j =>
    min (Real.exp (u*(j:ℝ))) (Real.exp (v*((n:ℝ)-(j:ℝ))))
  have huv : 0 < u+v := add_pos hu hv
  have hx0 : 0 ≤ x :=
    div_nonneg (mul_nonneg hv.le (Nat.cast_nonneg n)) huv.le
  have hxN : x ≤ (n:ℝ) := by
    dsimp only [x]
    apply (div_le_iff₀ huv).2
    calc
      v*(n:ℝ) ≤ (u+v)*(n:ℝ) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hu]) (Nat.cast_nonneg n)
      _ = (n:ℝ)*(u+v) := mul_comm _ _
  have hxH : u*x = H := by
    dsimp only [x, H]
    field_simp [huv.ne'] <;> ring
  have hyH : v*((n:ℝ)-x) = H := by
    dsimp only [x, H]
    field_simp [huv.ne'] <;> ring
  let m : ℕ := ⌊x⌋₊
  have hmlo : (m:ℝ) ≤ x := Nat.floor_le hx0
  have hmhi : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  have hmN : m ≤ n := by exact_mod_cast (hmlo.trans hxN)
  have hUm : u*(m:ℝ) ≤ H := by
    calc
      u*(m:ℝ) ≤ u*x := mul_le_mul_of_nonneg_left hmlo hu.le
      _ = H := hxH
  have hVm : v*((n:ℝ)-((m:ℝ)+1)) ≤ H := by
    calc
      v*((n:ℝ)-((m:ℝ)+1)) ≤ v*((n:ℝ)-x) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hmhi.le _) hv.le
      _ = H := hyH
  have hB : 0 ≤ B := (Real.exp_pos H).le
  have hleft :
      (∑ j ∈ Finset.range (m+1), F j) ≤ B*(1-Real.exp (-u))⁻¹ := by
    calc
      (∑ j ∈ Finset.range (m+1), F j) =
          ∑ k ∈ Finset.range (m+1), F (m-k) := by
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect F (m+1)).symm
      _ ≤ ∑ k ∈ Finset.range (m+1), B*(Real.exp (-u))^k := by
        apply Finset.sum_le_sum
        intro k hk
        have hkm : k ≤ m := by
          have hh := Finset.mem_range.mp hk
          omega
        have harg : u*((m-k:ℕ):ℝ) ≤ H+(k:ℝ)*(-u) := by
          rw [Nat.cast_sub hkm]
          calc
            u*((m:ℝ)-(k:ℝ)) = u*(m:ℝ)+(k:ℝ)*(-u) := by ring
            _ ≤ H+(k:ℝ)*(-u) := add_le_add hUm (le_refl ((k:ℝ)*(-u)))
        calc
          F (m-k) ≤ Real.exp (u*((m-k:ℕ):ℝ)) := min_le_left _ _
          _ ≤ Real.exp (H+(k:ℝ)*(-u)) := Real.exp_le_exp.mpr harg
          _ = B*(Real.exp (-u))^k := by
            rw [Real.exp_add, Real.exp_nat_mul] <;> rfl
      _ ≤ B*(1-Real.exp (-u))⁻¹ :=
        r49_scaled_exp_tail u B hu hB (m+1)
  have hright :
      (∑ k ∈ Finset.range (n-m), F (m+1+k)) ≤ B*(1-Real.exp (-v))⁻¹ := by
    calc
      (∑ k ∈ Finset.range (n-m), F (m+1+k)) ≤
          ∑ k ∈ Finset.range (n-m), B*(Real.exp (-v))^k := by
        apply Finset.sum_le_sum
        intro k _
        have harg : v*((n:ℝ)-((m+1+k:ℕ):ℝ)) ≤ H+(k:ℝ)*(-v) := by
          simp only [Nat.cast_add, Nat.cast_one]
          calc
            v*((n:ℝ)-((m:ℝ)+1+(k:ℝ))) =
                v*((n:ℝ)-((m:ℝ)+1))+(k:ℝ)*(-v) := by ring
            _ ≤ H+(k:ℝ)*(-v) := add_le_add hVm (le_refl ((k:ℝ)*(-v)))
        calc
          F (m+1+k) ≤ Real.exp (v*((n:ℝ)-((m+1+k:ℕ):ℝ))) :=
            min_le_right _ _
          _ ≤ Real.exp (H+(k:ℝ)*(-v)) := Real.exp_le_exp.mpr harg
          _ = B*(Real.exp (-v))^k := by
            rw [Real.exp_add, Real.exp_nat_mul] <;> rfl
      _ ≤ B*(1-Real.exp (-v))⁻¹ :=
        r49_scaled_exp_tail v B hv hB (n-m)
  have hsplit : (m+1)+(n-m) = n+1 := by omega
  calc
    (∑ i ∈ Finset.range (n+1),
      min (Real.exp (u*(i:ℝ))) (Real.exp (v*((n:ℝ)-(i:ℝ))))) =
        (∑ j ∈ Finset.range (m+1), F j) +
          (∑ k ∈ Finset.range (n-m), F (m+1+k)) := by
      change (∑ i ∈ Finset.range (n+1), F i) = _
      rw [← hsplit, Finset.sum_range_add]
    _ ≤ B*(1-Real.exp (-u))⁻¹+B*(1-Real.exp (-v))⁻¹ :=
      add_le_add hleft hright
    _ = _ := by dsimp only [B,H]; ring

-- Helpers for using the bound with the two shifted clock sums.
theorem r49_exp_log_mul_nat {q : ℝ} (hq : 0 < q) (j : ℕ) :
    Real.exp (Real.log q * (j:ℝ)) = q^j := by
  rw [mul_comm (Real.log q) (j:ℝ), Real.exp_nat_mul, Real.exp_log hq]

theorem r49_sum_drop_last_le (f : ℕ → ℝ) (r : ℕ)
    (hf : 0 ≤ f r) :
    (∑ i ∈ Finset.range r, f i) ≤
      ∑ i ∈ Finset.range (r+1), f i := by
  rw [Finset.sum_range_succ]
  linarith only [hf]

theorem r49_sum_drop_ends_le (f : ℕ → ℝ) (r : ℕ)
    (h0 : 0 ≤ f 0) (hR : 0 ≤ f (r+1)) :
    (∑ i ∈ Finset.range r, f (i+1)) ≤
      ∑ i ∈ Finset.range ((r+1)+1), f i := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  linarith only [h0,hR]

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.two_sided_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.two_sided_clock

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.tent_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.tent_sum_le


