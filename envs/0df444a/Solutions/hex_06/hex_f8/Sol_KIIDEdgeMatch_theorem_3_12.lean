-- Prove2me | solution 1 for KIIDEdgeMatch.theorem_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:48:00.602486+00:00
-- url     : https://prove2.me/submissions/ebd460a1-0850-4ab3-bc57-a84fee8737ca

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
import Theorems.hex_03.hex_84.Thm_KIIDEdgeMatch_bsm_value_decomp
import Theorems.hex_ab.hex_72.Thm_KIIDEdgeMatch_lemma_3_2
import Theorems.hex_25.hex_09.Thm_KIIDEdgeMatch_lemma_2_1
import Theorems.hex_a2.hex_36.Thm_KIIDEdgeMatch_lemma_3_11
import Theorems.hex_5c.hex_66.Thm_KIIDEdgeMatch_w_recurrence

universe u

namespace KIIDEdgeMatch
open Classical
/-! ### Expectations over arrival lists -/
namespace ExpL
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem cardE_pos (G : TypeGraph V E) : 0 < Fintype.card E := by
  have := G.nonempty; exact Fintype.card_pos

theorem expectList_zero (X : List E → ℝ) : G.expectList 0 X = X [] := by
  simp [TypeGraph.expectList, expect]

theorem expectList_succ (k : ℕ) (X : List E → ℝ) :
    G.expectList (k + 1) X =
      (1 / (Fintype.card E : ℝ)) * ∑ e : E, G.expectList k (fun K => X (e :: K)) := by
  unfold TypeGraph.expectList expect
  rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_succ]
  have key : ∀ a : ℝ, a / ((Fintype.card E : ℝ) ^ k * Fintype.card E) =
      1 / (Fintype.card E : ℝ) * (a / (Fintype.card E : ℝ) ^ k) := by
    intro a; field_simp
  rw [← Finset.sum_div]
  exact key _

theorem expectList_const (k : ℕ) (c : ℝ) : G.expectList k (fun _ => c) = c := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  push_cast
  field_simp

theorem expectList_add (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K + Y K) = G.expectList k X + G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_add_distrib, add_div]

theorem expectList_sub (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K - Y K) = G.expectList k X - G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expectList_mul_const (k : ℕ) (c : ℝ) (X : List E → ℝ) :
    G.expectList k (fun K => c * X K) = c * G.expectList k X := by
  unfold TypeGraph.expectList expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expectList_sum {ι : Type*} (s : Finset ι) (k : ℕ) (X : ι → List E → ℝ) :
    G.expectList k (fun K => ∑ i ∈ s, X i K) = ∑ i ∈ s, G.expectList k (X i) := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_comm, Finset.sum_div]

theorem expectList_mono (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K ≤ Y K) :
    G.expectList k X ≤ G.expectList k Y := by
  unfold TypeGraph.expectList expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h _ (List.length_ofFn)) (by positivity)

theorem expectList_congr (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K = Y K) :
    G.expectList k X = G.expectList k Y :=
  le_antisymm (expectList_mono G k X Y fun K hK => (h K hK).le)
    (expectList_mono G k Y X fun K hK => (h K hK).ge)

theorem expectList_nonneg (k : ℕ) (X : List E → ℝ) (h : ∀ K, K.length = k → 0 ≤ X K) :
    0 ≤ G.expectList k X := by
  have := expectList_mono G k (fun _ => 0) X h
  rwa [expectList_const] at this

theorem expectList_append (r : ℕ) : ∀ (s : ℕ) (F : List E → ℝ),
    G.expectList (r + s) F = G.expectList r (fun K1 => G.expectList s (fun K2 => F (K1 ++ K2))) := by
  induction r with
  | zero => intro s F; simp [expectList_zero]
  | succ r ih =>
    intro s F
    rw [show r + 1 + s = (r + s) + 1 by omega, expectList_succ, expectList_succ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]
    rfl

theorem expectList_comm (r s : ℕ) (H : List E → List E → ℝ) :
    G.expectList r (fun K1 => G.expectList s (fun K2 => H K1 K2)) =
      G.expectList s (fun K2 => G.expectList r (fun K1 => H K1 K2)) := by
  unfold TypeGraph.expectList expect
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [div_div, div_div, mul_comm ((Fintype.card E : ℝ) ^ s)]

/-- probability that none of the arrivals lies in `T` -/
theorem expectList_avoid (k : ℕ) (T : Finset E) :
    G.expectList k (fun K => if ∀ f ∈ T, f ∉ K then (1 : ℝ) else 0) =
      (((Fintype.card E - T.card : ℕ) : ℝ) / Fintype.card E) ^ k := by
  unfold TypeGraph.expectList expect
  have hiff : ∀ ω : Fin k → E, (∀ f ∈ T, f ∉ List.ofFn ω) ↔ ∀ i, ω i ∉ T := by
    intro ω
    simp only [List.mem_ofFn]
    constructor
    · intro h i hi; exact h _ hi ⟨i, rfl⟩
    · rintro h f hf ⟨i, rfl⟩; exact h i hf
  simp_rw [hiff]
  rw [Finset.sum_boole, div_pow]
  congr 1
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : E) => e ∉ T))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
end ExpL
namespace NumG

/-- `1 - x ≥ exp(-x/(1-x))` for `x < 1`. -/
theorem exp_le_one_sub (x : ℝ) (h1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have heq : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp; ring
  rw [heq] at h
  rw [Real.exp_neg]
  have hE := Real.exp_pos (x / (1 - x))
  rw [inv_le_iff_one_le_mul₀ hE]
  rw [div_le_iff₀ hpos] at h
  linarith

theorem one_sub_le_exp_neg (y : ℝ) : 1 - y ≤ Real.exp (-y) := by
  have := Real.add_one_le_exp (-y); linarith

theorem p2_lower (m ρ : ℝ) (n : ℕ) (hm : 6 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : (n : ℝ) ≤ ρ * m) :
    Real.exp (-(2 * ρ)) * (1 - 4 / (m - 2)) ≤ (1 - 2 / m) ^ n := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hx1 : 2 / m < 1 := by rw [div_lt_one hm0]; linarith
  have hb := exp_le_one_sub (2 / m) hx1
  have heq : 2 / m / (1 - 2 / m) = 2 / (m - 2) := by field_simp
  rw [heq] at hb
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hb n
  rw [← Real.exp_nat_mul] at hpow
  have hle : (n : ℝ) * (2 / (m - 2)) ≤ 2 * ρ + 4 / (m - 2) := by
    have : (n : ℝ) * (2 / (m - 2)) = 2 * n / (m - 2) := by ring
    rw [this, show 2 * ρ + 4 / (m - 2) = (2 * ρ * (m - 2) + 4) / (m - 2) by field_simp]
    apply div_le_div_of_nonneg_right _ hm2.le
    nlinarith
  have h2 : Real.exp (-(2 * ρ + 4 / (m - 2))) ≤ Real.exp ((n : ℝ) * -(2 / (m - 2))) := by
    apply Real.exp_le_exp.mpr; linarith
  have h3 : Real.exp (-(2 * ρ + 4 / (m - 2))) = Real.exp (-(2 * ρ)) * Real.exp (-(4 / (m - 2))) := by
    rw [← Real.exp_add]; ring_nf
  have h4 := one_sub_le_exp_neg (4 / (m - 2))
  have hE := Real.exp_pos (-(2 * ρ))
  calc Real.exp (-(2 * ρ)) * (1 - 4 / (m - 2)) ≤ Real.exp (-(2 * ρ)) * Real.exp (-(4 / (m - 2))) :=
        mul_le_mul_of_nonneg_left h4 hE.le
    _ = _ := h3.symm
    _ ≤ _ := h2
    _ ≤ _ := hpow

theorem p1_lower (m ρ : ℝ) (n : ℕ) (hm : 6 ≤ m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hr : (n : ℝ) ≤ ρ * m) :
    Real.exp (-ρ) * (1 - 4 / (m - 2)) ≤ (1 - 1 / m) ^ n := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have hx1 : 1 / m < 1 := by rw [div_lt_one hm0]; linarith
  have hb := exp_le_one_sub (1 / m) hx1
  have heq : 1 / m / (1 - 1 / m) = 1 / (m - 1) := by field_simp
  rw [heq] at hb
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hb n
  rw [← Real.exp_nat_mul] at hpow
  have hle : (n : ℝ) * (1 / (m - 1)) ≤ ρ + 1 / (m - 1) := by
    have : (n : ℝ) * (1 / (m - 1)) = n / (m - 1) := by ring
    rw [this, show ρ + 1 / (m - 1) = (ρ * (m - 1) + 1) / (m - 1) by field_simp]
    apply div_le_div_of_nonneg_right _ hm1.le
    nlinarith
  have h2 : Real.exp (-(ρ + 1 / (m - 1))) ≤ Real.exp ((n : ℝ) * -(1 / (m - 1))) := by
    apply Real.exp_le_exp.mpr; linarith
  have h3 : Real.exp (-(ρ + 1 / (m - 1))) = Real.exp (-ρ) * Real.exp (-(1 / (m - 1))) := by
    rw [← Real.exp_add]; ring_nf
  have h4 := one_sub_le_exp_neg (1 / (m - 1))
  have h5 : 1 / (m - 1) ≤ 4 / (m - 2) := by
    rw [div_le_div_iff₀ hm1 hm2]; nlinarith
  have hE := Real.exp_pos (-ρ)
  calc Real.exp (-ρ) * (1 - 4 / (m - 2)) ≤ Real.exp (-ρ) * (1 - 1 / (m - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hE.le
    _ ≤ Real.exp (-ρ) * Real.exp (-(1 / (m - 1))) := mul_le_mul_of_nonneg_left h4 hE.le
    _ = _ := h3.symm
    _ ≤ _ := h2
    _ ≤ _ := hpow

theorem p1_upper (m ρ : ℝ) (n : ℕ) (hm : 6 ≤ m) (hr : ρ * m - 1 ≤ (n : ℝ)) :
    (1 - 1 / m) ^ n ≤ Real.exp (-ρ) * (1 + 2 / m) := by
  have hm0 : 0 < m := by linarith
  have hx1 : 1 / m < 1 := by rw [div_lt_one hm0]; linarith
  have h0 : 0 ≤ 1 - 1 / m := by linarith
  have hb : 1 - 1 / m ≤ Real.exp (-(1 / m)) := one_sub_le_exp_neg _
  have hpow := pow_le_pow_left₀ h0 hb n
  rw [← Real.exp_nat_mul] at hpow
  have h2 : Real.exp ((n : ℝ) * -(1 / m)) ≤ Real.exp (-ρ + 1 / m) := by
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) * -(1 / m) = -(n / m) := by ring
    rw [this]
    have : ρ - 1 / m ≤ n / m := by
      rw [show ρ - 1 / m = (ρ * m - 1) / m by field_simp]
      exact div_le_div_of_nonneg_right hr hm0.le
    linarith
  have h3 : Real.exp (1 / m) ≤ 1 + 2 / m := by
    have hy := one_sub_le_exp_neg (1 / m)
    have hE := Real.exp_pos (1 / m)
    rw [Real.exp_neg] at hy
    have : Real.exp (1 / m) * (1 - 1 / m) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hy hE.le
      rwa [mul_inv_cancel₀ hE.ne'] at this
    have hk : 1 ≤ (1 + 2 / m) * (1 - 1 / m) := by
      have : (1 + 2 / m) * (1 - 1 / m) = 1 + (m - 2) / (m * m) := by field_simp; ring
      rw [this]
      have : 0 ≤ (m - 2) / (m * m) := by apply div_nonneg <;> nlinarith
      linarith
    nlinarith
  calc (1 - 1 / m) ^ n ≤ _ := hpow
    _ ≤ _ := h2
    _ = Real.exp (-ρ) * Real.exp (1 / m) := by rw [← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

theorem exp_098_ge : (2.6644 : ℝ) ≤ Real.exp 0.98 := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.98) (by norm_num) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem exp_098_le : Real.exp 0.98 ≤ 2.6645 := by
  have h := Real.exp_bound' (x := 0.98) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem exp_092_le : Real.exp 0.92 ≤ 2.5093 := by
  have h := Real.exp_bound' (x := 0.92) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem exp_neg_098_le : Real.exp (-0.98) ≤ 0.37532 := by
  rw [Real.exp_neg]
  have hE := Real.exp_pos 0.98
  rw [inv_le_comm₀ hE (by norm_num)]
  have := exp_098_ge
  have : (0.37532 : ℝ)⁻¹ ≤ 2.6644 := by norm_num
  linarith

theorem cConst_ge : (3.4 : ℝ) ≤ cConst 0.98 0.0034 0.068 := by
  unfold cConst
  have hx1 := exp_098_ge
  have hx2 := exp_098_le
  have hy1 := Real.exp_one_gt_d9
  have hy2 := Real.exp_one_lt_d9
  set x := Real.exp 0.98
  set y := Real.exp 1
  have hy0 : 0 < y - 1 := by linarith
  set q := (2 * x - 1) / (y - 1) with hq
  have hq1 : 2.5094 ≤ q := by rw [hq, le_div_iff₀ hy0]; nlinarith
  have hq2 : q ≤ 2.5194 := by rw [hq, div_le_iff₀ hy0]; nlinarith
  have hL : 0.92 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := exp_092_le; linarith
  have hyq : y * (2 * x - 1) / (y - 1) = y * q := by rw [hq, mul_div_assoc]
  rw [hyq]
  have : y * q ≤ 2.7182818286 * 2.5194 := mul_le_mul hy2.le hq2 (by linarith) (by norm_num)
  nlinarith

theorem final_ineq (A t s : ℝ) (hA0 : 0 < A) (hA : A ≤ 0.37532) (ht0 : 0 ≤ t) (ht : t ≤ 0.000002)
    (hs0 : 0 ≤ s) (hs : s ≤ 0.000005) :
    0.6342 ≤ 1 - A * (1 + t) + (1 - 0.001) * 0.068 * (A ^ 2 * (1 - s)) := by
  have h1 : 0 ≤ (0.37532 - A) * (1 - 0.999 * 0.068 * (A + 0.37532)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : A * t ≤ 0.37532 * 0.000002 := mul_le_mul hA ht ht0 (by norm_num)
  have h3 : A ^ 2 * s ≤ 0.37532 ^ 2 * 0.000005 :=
    mul_le_mul (pow_le_pow_left₀ hA0.le hA 2) hs hs0 (by norm_num)
  nlinarith

theorem one_sub_inv_e : (0.6342 : ℝ) * (1.0001 * (1 - 0.0034)) ≤ 1 - 1 / Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  have : 1 / Real.exp 1 ≤ 1 / 2.7182818283 := one_div_le_one_div_of_le (by norm_num) h.le
  have : (1 : ℝ) / 2.7182818283 ≤ 0.36787945 := by norm_num
  have : (0.6342 : ℝ) * (1.0001 * (1 - 0.0034)) ≤ 1 - 0.36787945 := by norm_num
  linarith

end NumG
namespace T39

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem card_le_nu (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) :
    M.card ≤ G.nu := by
  unfold TypeGraph.nu
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)

theorem nu_le_card (M : Finset E) (hM : G.IsMaxMatching M) : G.nu ≤ M.card := by
  unfold TypeGraph.nu
  refine Finset.sup_le fun M' hM' => ?_
  have := hM.2 M' (Finset.mem_filter.mp hM').2
  simpa using this

theorem opt_le_nu {k : ℕ} (ω : Fin k → E) : G.opt ω ≤ G.nu := by
  unfold TypeGraph.opt
  refine Finset.sup_le fun M' hM' => ?_
  exact card_le_nu G M' (Finset.mem_filter.mp hM').2

theorem expOpt_le_nu : G.expOpt ≤ G.nu := by
  unfold TypeGraph.expOpt expect
  have hm : (0 : ℝ) < Fintype.card E := by
    have := G.nonempty
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (pow_pos hm _)]
  calc (∑ ω : Fin G.m → E, (G.opt ω : ℝ)) ≤ ∑ ω : Fin G.m → E, (G.nu : ℝ) :=
        Finset.sum_le_sum fun ω _ => by exact_mod_cast opt_le_nu G ω
    _ = G.nu * (Fintype.card E : ℝ) ^ G.m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        simp [TypeGraph.m]; ring

theorem pow_le_exp_neg_one (m : ℕ) (hm : 1 ≤ m) : (1 - 1 / (m : ℝ)) ^ m ≤ 1 / Real.exp 1 := by
  have h0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have h1 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (m : ℝ))); linarith
  calc (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-(1 / (m : ℝ))) ^ m := pow_le_pow_left₀ h0 h1 m
    _ = 1 / Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have : (m : ℝ) ≠ 0 := by linarith
        rw [show (m : ℝ) * -(1 / (m : ℝ)) = -1 by field_simp, Real.exp_neg, one_div]

theorem phaseOne_one : G.phaseOneRounds 1 = G.m := by
  simp [TypeGraph.phaseOneRounds]

theorem m2_rho_one (M : Finset E) :
    G.expectList G.m (fun ω => ((G.bsmM2 M 1 ω).card : ℝ)) = 0 := by
  rw [ExpL.expectList_congr G G.m _ (fun _ => 0) (fun K hK => ?_), ExpL.expectList_const]
  simp only [TypeGraph.bsmM2, phaseOne_one]
  rw [List.drop_eq_nil_of_le (by omega)]
  simp [TypeGraph.greedySet, TypeGraph.runFrom]

end T39
namespace T312

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem Ew_mono (M : Finset E) (ρ : ℝ) : Monotone (fun k => G.expectList k (G.w M ρ)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [w_recurrence G M ρ k]
  have h1 : 0 ≤ G.expectList k (G.Delta M ρ) :=
    ExpL.expectList_nonneg _ _ _ (fun K _ => by unfold TypeGraph.Delta; positivity)
  have h2 := div_nonneg h1 (Nat.cast_nonneg (α := ℝ) G.m)
  linarith

end T312
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution :
    ∃ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E), N ≤ G.nu →
      ∀ M : Finset E, G.IsMaxMatching M →
        0.6342 * G.expOpt ≤ G.expAlg (G.bsmAlg M 0.0034 0.98) := by
  have hc := NumG.cConst_ge
  obtain ⟨M0, hM0⟩ := lemma_2_1 0.0001 (by norm_num)
  obtain ⟨N1, hN1⟩ := lemma_3_11 0.98 0.0034 0.068 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) 0.001 (by norm_num)
  refine ⟨max (max 1000000 M0) N1, ?_⟩
  intro V E _ _ G hN M hM
  have hnuM : (M.card : ℝ) = G.nu := by
    exact_mod_cast le_antisymm (T39.card_le_nu G M hM.1) (T39.nu_le_card G M hM)
  have hνm : G.nu ≤ G.m := (T39.nu_le_card G M hM).trans (Finset.card_le_univ M)
  have hN' : max 1000000 M0 ≤ G.nu := (le_max_left _ _).trans hN
  have hm0 : M0 ≤ G.m := (le_max_right _ _).trans (hN'.trans hνm)
  have hmN : 1000000 ≤ G.m := (le_max_left _ _).trans (hN'.trans hνm)
  have hm6 : (1000000 : ℝ) ≤ G.m := by exact_mod_cast hmN
  have hopt := T39.expOpt_le_nu G
  have hn0 : (0 : ℝ) ≤ G.nu := Nat.cast_nonneg _
  unfold TypeGraph.bsmAlg TypeGraph.bsmRho
  by_cases hLP : G.LPstar < (1 - 0.0034) * G.nu
  · rw [if_pos hLP, bsm_value_decomp G M hM 1 (by norm_num) le_rfl, T39.m2_rho_one,
      T39.phaseOne_one, hnuM]
    have h21 := hM0 V E G hm0
    have hp := T39.pow_le_exp_neg_one G.m (by omega)
    have hc := NumG.one_sub_inv_e
    have h1 : G.expOpt ≤ 1.0001 * (1 - 0.0034) * G.nu := by
      have : (1 + 0.0001 : ℝ) * G.LPstar ≤ (1 + 0.0001) * ((1 - 0.0034) * G.nu) :=
        mul_le_mul_of_nonneg_left hLP.le (by norm_num)
      linarith
    have h2 : (G.nu : ℝ) * (1 - 1 / Real.exp 1) ≤ G.nu * (1 - (1 - 1 / (G.m : ℝ)) ^ G.m) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    nlinarith [mul_le_mul_of_nonneg_left hc hn0]
  · rw [if_neg hLP]
    push_neg at hLP
    rw [bsm_value_decomp G M hM 0.98 (by norm_num) (by norm_num), hnuM]
    have h32 := lemma_3_2 G M hM 0.98 (by norm_num) (by norm_num)
    have hr1 : ((G.phaseOneRounds 0.98 : ℕ) : ℝ) ≤ 0.98 * G.m := Nat.floor_le (by positivity)
    have hr2 : 0.98 * (G.m : ℝ) - 1 ≤ (G.phaseOneRounds 0.98 : ℕ) := by
      have := Nat.lt_floor_add_one (0.98 * (G.m : ℝ))
      unfold TypeGraph.phaseOneRounds; linarith
    set r := G.phaseOneRounds 0.98 with hrdef
    have hrm : r ≤ G.m := by
      have : (r : ℝ) ≤ G.m := by linarith
      exact_mod_cast this
    -- the Lemma 3.11 round count k* ≤ m - r
    have hw11 := hN1 V E G ((le_max_right _ _).trans hN) hLP M hM
    set ks := ⌊0.068 * (G.m : ℝ) / cConst 0.98 0.0034 0.068⌋₊ with hks
    have hks1 : (ks : ℝ) ≤ 0.02 * G.m := by
      have hc0 : 0 < cConst 0.98 0.0034 0.068 := by linarith
      have h1 : (ks : ℝ) ≤ 0.068 * (G.m : ℝ) / cConst 0.98 0.0034 0.068 :=
        Nat.floor_le (by positivity)
      have h2 : 0.068 * (G.m : ℝ) / cConst 0.98 0.0034 0.068 ≤ 0.068 * (G.m : ℝ) / 3.4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hc
      have h3 : 0.068 * (G.m : ℝ) / 3.4 = 0.02 * G.m := by ring
      linarith
    have hksle : ks ≤ G.m - r := by
      have : (ks : ℝ) + r ≤ G.m := by linarith
      have : ks + r ≤ G.m := by exact_mod_cast this
      omega
    have hmono : G.expectList ks (G.w M 0.98) ≤ G.expectList (G.m - r) (G.w M 0.98) :=
      T312.Ew_mono G M 0.98 hksle
    have hw := hw11.trans hmono
    have hwE : G.expectList (G.m - r) (G.w M 0.98) =
        G.expectList (G.m - r) (fun K => (G.gHat M K : ℝ)) +
          Real.exp 0.98 * G.expectList (G.m - r) (fun K => (G.gBar M K : ℝ)) := by
      rw [← ExpL.expectList_mul_const, ← ExpL.expectList_add]; rfl
    rw [hwE] at hw
    have hgh : 0 ≤ G.expectList (G.m - r) (fun K => (G.gHat M K : ℝ)) :=
      ExpL.expectList_nonneg _ _ _ (fun _ _ => Nat.cast_nonneg _)
    have hgb : 0 ≤ G.expectList (G.m - r) (fun K => (G.gBar M K : ℝ)) :=
      ExpL.expectList_nonneg _ _ _ (fun _ _ => Nat.cast_nonneg _)
    set gh := G.expectList (G.m - r) (fun K => (G.gHat M K : ℝ))
    set gb := G.expectList (G.m - r) (fun K => (G.gBar M K : ℝ))
    set m2 := G.expectList G.m (fun ω => ((G.bsmM2 M 0.98 ω).card : ℝ))
    have hm6' : (6 : ℝ) ≤ G.m := by linarith
    have hp2 := NumG.p2_lower (G.m : ℝ) 0.98 r hm6' (by norm_num) (by norm_num) hr1
    have hp1 := NumG.p1_lower (G.m : ℝ) 0.98 r hm6' (by norm_num) (by norm_num) hr1
    have hp1u := NumG.p1_upper (G.m : ℝ) 0.98 r hm6' hr2
    have hB : Real.exp (-(2 * 0.98)) = Real.exp (-0.98) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    have hAe : Real.exp (-0.98) * Real.exp 0.98 = 1 := by rw [← Real.exp_add]; norm_num
    rw [hB] at hp2
    set A := Real.exp (-0.98) with hAdef
    have hA0 : 0 < A := Real.exp_pos _
    set s := 4 / ((G.m : ℝ) - 2) with hsdef
    set t := 2 / (G.m : ℝ) with htdef
    have hs0 : 0 ≤ s := div_nonneg (by norm_num) (by linarith)
    have hs : s ≤ 0.000005 := by rw [hsdef, div_le_iff₀ (by linarith)]; linarith
    have ht0 : 0 ≤ t := div_nonneg (by norm_num) (by linarith)
    have ht : t ≤ 0.000002 := by rw [htdef, div_le_iff₀ (by linarith)]; linarith
    have hs1 : 0 ≤ 1 - s := by linarith
    have hm2 : A ^ 2 * (1 - s) * ((1 - 0.001) * 0.068 * G.nu) ≤ m2 := by
      have e1 : A ^ 2 * (1 - s) * gh ≤ (1 - 2 / (G.m : ℝ)) ^ r * gh :=
        mul_le_mul_of_nonneg_right hp2 hgh
      have e2 : A * (1 - s) * gb ≤ (1 - 1 / (G.m : ℝ)) ^ r * gb :=
        mul_le_mul_of_nonneg_right hp1 hgb
      have e3 : A ^ 2 * (1 - s) * ((1 - 0.001) * 0.068 * G.nu) ≤
          A ^ 2 * (1 - s) * (gh + Real.exp 0.98 * gb) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      have e4 : A ^ 2 * (1 - s) * (gh + Real.exp 0.98 * gb) =
          A ^ 2 * (1 - s) * gh + A * (1 - s) * gb * (A * Real.exp 0.98) := by ring
      rw [hAe, mul_one] at e4
      linarith
    have hf := NumG.final_ineq A t s hA0 NumG.exp_neg_098_le ht0 ht hs0 hs
    have h3 : (G.nu : ℝ) * (1 - A * (1 + t)) ≤ G.nu * (1 - (1 - 1 / (G.m : ℝ)) ^ r) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0
    nlinarith [mul_le_mul_of_nonneg_left hf hn0]
