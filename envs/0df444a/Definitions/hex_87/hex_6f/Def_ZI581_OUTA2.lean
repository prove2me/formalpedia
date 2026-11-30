-- Prove2me | Definitions.hex_87.hex_6f.Def_ZI581_OUTA2
-- name    : ZI581_OUTA2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:21.62089+00:00
-- url     : https://prove2.me/theorems/876fead0-528f-499c-b39c-66658dea400e
-- title:
--   Zamir reduction library: OUTA2
-- statement:
--   Library chunk proving the probability analysis of Proposition 2.1 and the self-correction step: with a $(1-10^{-6})$-inverter, the verified complementary Schur complement procedure multiplies uniformly random matrices except with probability $\le 0.0422$, and $A$ self-correcting attempts compute $XY$ except with probability $\le 4^{-A}+A2^{-d_F}$.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_04.hex_88.Def_ZamirInversion581_Mult_SchurExecution
import Definitions.hex_af.hex_bb.Def_ZI581_OUTA1

section
set_option autoImplicit false
open Finset
namespace ZamirInversion581.Mult.FAO23
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem card_matrix (n : ℕ) : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Fin n → Fin n → F) = _
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_fun, pow_mul]
theorem card_isUnit (n : ℕ) [DecidablePred (fun A : Matrix (Fin n) (Fin n) F => IsUnit A)] :
    ((univ.filter (fun A : Matrix (Fin n) (Fin n) F => IsUnit A)).card : ℝ) =
      ∏ i ∈ range n, ((Fintype.card F : ℝ) ^ n - (Fintype.card F : ℝ) ^ i) := by
  classical
  have h1 : (univ.filter (fun A : Matrix (Fin n) (Fin n) F => IsUnit A)).card =
      Nat.card {s : Fin n → Fin n → F // LinearIndependent F s} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun A =>
      (Matrix.linearIndependent_rows_iff_isUnit (A := A)).symm))
  have h2 : Nat.card {s : Fin n → Fin n → F // LinearIndependent F s} =
      ∏ i : Fin n, (Fintype.card F ^ (Module.finrank F (Fin n → F)) - Fintype.card F ^ i.val) :=
    card_linearIndependent (K := F) (V := Fin n → F) (k := n) (by simp)
  rw [h1, h2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun i => (((Fintype.card F ^ n - Fintype.card F ^ i : ℕ)) : ℝ))]
  apply prod_congr rfl
  intro i hi
  have : Fintype.card F ^ i ≤ Fintype.card F ^ n :=
    Nat.pow_le_pow_right Fintype.card_pos (by simp at hi; omega)
  push_cast [this]
  ring
theorem q_ge_two : (2 : ℝ) ≤ Fintype.card F := by
  have := Fintype.one_lt_card (α := F)
  exact_mod_cast this
theorem unifProb_isUnit (n : ℕ) :
    unifProb (fun A : Matrix (Fin n) (Fin n) F => IsUnit A) = gammaN n F := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by linarith [q_ge_two (F := F)]
  unfold unifProb gammaN
  rw [card_isUnit, card_matrix]
  push_cast
  rw [pow_mul, ← Finset.prod_range_reflect (fun i => (1 - ((Fintype.card F : ℝ) ^ (i + 1))⁻¹)) n]
  rw [show ((Fintype.card F : ℝ) ^ n) ^ n = ∏ _i ∈ range n, (Fintype.card F : ℝ) ^ n by simp]
  rw [← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [mem_range] at hi
  have hpow : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - 1 - i + 1) * (Fintype.card F : ℝ) ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  field_simp
theorem gammaN_eq (n : ℕ) : gammaN n F = ∏ i ∈ range n, (1 - ((Fintype.card F : ℝ) ^ (i + 1))⁻¹) := rfl
theorem gammaN_nonneg (n : ℕ) : 0 ≤ gammaN n F := by
  rw [gammaN_eq]
  apply prod_nonneg
  intro i _
  have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (i + 1) := one_le_pow₀ (by linarith [q_ge_two (F := F)])
  have := inv_le_one_of_one_le₀ h1
  linarith
theorem gammaN_le_one (n : ℕ) : gammaN n F ≤ 1 := by
  rw [gammaN_eq]
  apply prod_le_one
  · intro i _
    have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (i + 1) := one_le_pow₀ (by linarith [q_ge_two (F := F)])
    have := inv_le_one_of_one_le₀ h1
    linarith
  · intro i _
    have : 0 ≤ ((Fintype.card F : ℝ) ^ (i + 1))⁻¹ := by positivity
    linarith
theorem gamma_two_bound (n : ℕ) :
    1 / 4 + (1 / 2 : ℝ) ^ (n + 1) ≤ ∏ i ∈ range n, (1 - ((2 : ℝ) ^ (i + 1))⁻¹) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; norm_num
    set y : ℝ := (1 / 2 : ℝ) ^ (k + 1) with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y ≤ 1 / 4 := by
      rw [hy]; calc (1/2 : ℝ) ^ (k+1) ≤ (1/2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/4 := by norm_num
    have e1 : ((2 : ℝ) ^ (k + 1))⁻¹ = y := by rw [hy, one_div, inv_pow]
    have e2 : (1 / 2 : ℝ) ^ (k + 1 + 1) = y / 2 := by rw [hy, pow_succ]; ring
    rw [e1, e2]
    have hP : 0 ≤ 1 - y := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih hP]
theorem quarter_le_gammaN (n : ℕ) : (1 : ℝ) / 4 ≤ gammaN n F := by
  rw [gammaN_eq]
  have h0 : (0:ℝ) ≤ (1/2) ^ (n+1) := by positivity
  calc (1 : ℝ) / 4 ≤ 1 / 4 + (1 / 2 : ℝ) ^ (n + 1) := by linarith
    _ ≤ ∏ i ∈ range n, (1 - ((2 : ℝ) ^ (i + 1))⁻¹) := gamma_two_bound n
    _ ≤ _ := by
      apply prod_le_prod
      · intro i _
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
        have := inv_le_one_of_one_le₀ h1
        linarith
      · intro i _
        have h2 : (2 : ℝ) ^ (i + 1) ≤ (Fintype.card F : ℝ) ^ (i + 1) :=
          pow_le_pow_left₀ (by norm_num) (q_ge_two (F := F)) _
        have := inv_anti₀ (by positivity) h2
        linarith
section Exposure
theorem card_filter_mem_submodule {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [DecidableEq V] (U : Submodule F V) [DecidablePred (· ∈ U)] :
    (univ.filter (· ∈ U)).card = Fintype.card F ^ Module.finrank F U := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank (K := F) (V := U)
variable (n : ℕ)
def ee (j : Fin n) : Fin n → F := Pi.single j 1
def gg (k : ℕ) (hk : k ≤ n) (f : Fin k → Fin n → F) : Fin k → Fin n → F :=
  fun i => ee (F := F) n (Fin.castLE hk i) - f i
open Classical in
noncomputable def TT (k : ℕ) (hk : k ≤ n) : Finset (Fin k → Fin n → F) :=
  univ.filter (fun f => LinearIndependent F f ∧ LinearIndependent F (gg n k hk f))
open Classical in
noncomputable def Good (k : ℕ) (hk : k < n) (f : Fin k → Fin n → F) : Finset (Fin n → F) :=
  univ.filter (fun x => x ∉ Submodule.span F (Set.range f) ∧
    ee (F := F) n ⟨k, hk⟩ - x ∉ Submodule.span F (Set.range (gg n k hk.le f)))
theorem gg_snoc (k : ℕ) (hk : k + 1 ≤ n) (f : Fin k → Fin n → F) (x : Fin n → F) :
    gg n (k + 1) hk (Fin.snoc f x) = Fin.snoc (gg n k (by omega) f) (ee (F := F) n ⟨k, by omega⟩ - x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [gg, Fin.snoc_last]
    congr 2
  · simp only [gg, Fin.snoc_castSucc]
    congr 2
theorem mem_TT_snoc (k : ℕ) (hk : k + 1 ≤ n) (f : Fin k → Fin n → F) (x : Fin n → F) :
    Fin.snoc f x ∈ TT n (k + 1) hk ↔ f ∈ TT n k (by omega) ∧ x ∈ Good n k (by omega) f := by
  simp only [TT, Good, mem_filter, mem_univ, true_and, gg_snoc, linearIndependent_finSnoc]
  tauto
theorem card_TT_succ (k : ℕ) (hk : k + 1 ≤ n) :
    (TT (F := F) n (k + 1) hk).card = ∑ f ∈ TT n k (by omega), (Good (F := F) n k (by omega) f).card := by
  rw [← card_sigma]
  symm
  apply Finset.card_bij' (fun p _ => (Fin.snoc p.1 p.2 : Fin (k+1) → Fin n → F))
    (fun h _ => (⟨Fin.init h, h (Fin.last k)⟩ : Σ _ : Fin k → Fin n → F, Fin n → F))
  · intro p hp
    rw [mem_sigma] at hp
    exact (mem_TT_snoc n k hk p.1 p.2).2 hp
  · intro h hh
    rw [mem_sigma]
    rw [← Fin.snoc_init_self h] at hh
    exact (mem_TT_snoc n k hk _ _).1 hh
  · intro p _
    simp [Fin.init_snoc, Fin.snoc_last]
  · intro h _
    simp [Fin.snoc_init_self]
theorem card_univ_vec : (univ : Finset (Fin n → F)).card = Fintype.card F ^ n := by
  simp [Fintype.card_fun]
theorem card_span_eq (k : ℕ) (f : Fin k → Fin n → F) (hf : LinearIndependent F f)
    [DecidablePred (· ∈ Submodule.span F (Set.range f))] :
    (univ.filter (· ∈ Submodule.span F (Set.range f))).card = Fintype.card F ^ k := by
  rw [card_filter_mem_submodule, finrank_span_eq_card hf, Fintype.card_fin]
theorem card_shift_span (k : ℕ) (g : Fin k → Fin n → F) (hg : LinearIndependent F g) (e : Fin n → F)
    [DecidablePred (fun x : Fin n → F => e - x ∈ Submodule.span F (Set.range g))] :
    (univ.filter (fun x : Fin n → F => e - x ∈ Submodule.span F (Set.range g))).card = Fintype.card F ^ k := by
  classical
  rw [← card_span_eq n k g hg]
  apply Finset.card_bij' (fun x _ => e - x) (fun y _ => e - y)
  · intro x hx; simpa using hx
  · intro y hy; simpa using hy
  · intro x _; abel
  · intro y _; abel
theorem good_lb (k : ℕ) (hk : k < n) (f : Fin k → Fin n → F) (hf : f ∈ TT n k hk.le) :
    (Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ k ≤ (Good n k hk f).card := by
  classical
  simp only [TT, mem_filter, mem_univ, true_and] at hf
  set S1 := univ.filter (fun x : Fin n → F => x ∈ Submodule.span F (Set.range f))
  set S2 := univ.filter (fun x : Fin n → F => ee (F := F) n ⟨k, hk⟩ - x ∈ Submodule.span F (Set.range (gg n k hk.le f)))
  have h1 : S1.card = Fintype.card F ^ k := card_span_eq n k f hf.1
  have h2 : S2.card = Fintype.card F ^ k := card_shift_span n k _ hf.2 _
  have hsub : univ \ (S1 ∪ S2) ⊆ Good n k hk f := by
    intro x hx
    simp only [S1, S2, mem_sdiff, mem_univ, mem_union, mem_filter, true_and, not_or] at hx
    simp only [Good, mem_filter, mem_univ, true_and]
    exact hx
  have h3 := card_le_card hsub
  have h4 := card_union_le S1 S2
  have h5 : (univ : Finset (Fin n → F)).card ≤ (univ \ (S1 ∪ S2)).card + (S1 ∪ S2).card := by
    rw [card_sdiff_add_card_eq_card (subset_univ _)]
  rw [card_univ_vec] at h5
  have : (Fintype.card F ^ n : ℕ) ≤ (Good n k hk f).card + 2 * Fintype.card F ^ k := by omega
  have := (Nat.cast_le (α := ℝ)).2 this
  push_cast at this
  linarith
theorem card_TT_zero : (TT (F := F) n 0 (Nat.zero_le n)).card = 1 := by
  classical
  rw [card_eq_one]
  refine ⟨fun i => i.elim0, ?_⟩
  ext f
  simp only [TT, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; funext i; exact i.elim0
  · intro _; exact ⟨linearIndependent_empty_type, linearIndependent_empty_type⟩
theorem card_TT_lb (k : ℕ) (hk : k ≤ n) :
    ∏ j ∈ range k, ((Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ j) ≤ (TT (F := F) n k hk).card := by
  induction k with
  | zero => simp [card_TT_zero]
  | succ k ih =>
    rw [prod_range_succ, card_TT_succ n k hk]
    push_cast
    have hfac : 0 ≤ (Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ k := by
      have hq := q_ge_two (F := F)
      have : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - k - 1) * Fintype.card F * (Fintype.card F : ℝ) ^ k := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [this]
      have : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (n - k - 1) := one_le_pow₀ (by linarith)
      have hp : 0 < (Fintype.card F : ℝ) ^ k := by positivity
      have hq0 : (0:ℝ) ≤ Fintype.card F := by linarith
      have : 2 * (Fintype.card F : ℝ) ^ k ≤ (Fintype.card F : ℝ) ^ (n - k - 1) * Fintype.card F * (Fintype.card F : ℝ) ^ k := by
        calc 2 * (Fintype.card F : ℝ) ^ k ≤ Fintype.card F * (Fintype.card F : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hq hp.le
          _ ≤ (Fintype.card F : ℝ) ^ (n - k - 1) * Fintype.card F * (Fintype.card F : ℝ) ^ k := by
              rw [mul_assoc]
              exact le_mul_of_one_le_left (by positivity) this
      linarith
    calc (∏ j ∈ range k, ((Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ j)) *
          ((Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ k)
        ≤ ((TT (F := F) n k (by omega)).card : ℝ) * ((Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (ih (by omega)) hfac
      _ = ∑ f ∈ TT (F := F) n k (by omega), ((Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ k) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply sum_le_sum
          intro f hf
          exact good_lb n k (by omega) f hf
end Exposure
section LastColumn
variable (m : ℕ)
theorem good_last_refined (hm : 1 ≤ m) (f : Fin m → Fin (m + 1) → F) (hf : f ∈ TT (m + 1) m (by omega))
    (hUW : Submodule.span F (Set.range f) ≠ Submodule.span F (Set.range (gg (m + 1) m (by omega) f))) :
    (Fintype.card F : ℝ) ^ (m + 1) - 2 * (Fintype.card F : ℝ) ^ m + (Fintype.card F : ℝ) ^ (m - 1)
      ≤ (Good (m + 1) m (by omega) f).card := by
  classical
  simp only [TT, mem_filter, mem_univ, true_and] at hf
  set U := Submodule.span F (Set.range f) with hU
  set W := Submodule.span F (Set.range (gg (m + 1) m (by omega) f)) with hW
  have hfU : Module.finrank F U = m := by rw [hU, finrank_span_eq_card hf.1, Fintype.card_fin]
  have hfW : Module.finrank F W = m := by rw [hW, finrank_span_eq_card hf.2, Fintype.card_fin]
  have hV : Module.finrank F (Fin (m + 1) → F) = m + 1 := by simp
  have hlt : U < U ⊔ W := by
    refine lt_of_le_of_ne le_sup_left (fun h => hUW ?_)
    have hWU : W ≤ U := h ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hWU (by rw [hfU, hfW])).symm
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (U ⊔ W)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsupf : Module.finrank F ↥(U ⊔ W) = m + 1 := by omega
  have hinf : Module.finrank F ↥(U ⊓ W) = m - 1 := by omega
  have htop : U ⊔ W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hsupf, hV])
  have hmem : ee (F := F) (m + 1) ⟨m, by omega⟩ ∈ U ⊔ W := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  set S1 := univ.filter (fun x : Fin (m + 1) → F => x ∈ U)
  set S2 := univ.filter (fun x : Fin (m + 1) → F => ee (F := F) (m + 1) ⟨m, by omega⟩ - x ∈ W)
  have hS1 : S1.card = Fintype.card F ^ m := by
    rw [card_filter_mem_submodule, hfU]
  have hS2 : S2.card = Fintype.card F ^ m := card_shift_span (m + 1) m _ hf.2 _
  have hI : Fintype.card F ^ (m - 1) ≤ (S1 ∩ S2).card := by
    rw [← hinf, ← card_filter_mem_submodule (U ⊓ W)]
    apply Finset.card_le_card_of_injOn (fun t => y + t)
    · intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Submodule.mem_inf] at ht
      simp only [S1, S2, coe_inter, coe_filter, mem_univ, true_and, Set.mem_inter_iff, Set.mem_setOf_eq]
      refine ⟨U.add_mem hy ht.1, ?_⟩
      rw [← hyz]
      have : y + z - (y + t) = z - t := by abel
      rw [this]
      exact W.sub_mem hz ht.2
    · intro a _ b _ hab
      simpa using hab
  have hG : Good (m + 1) m (by omega) f = univ \ (S1 ∪ S2) := by
    ext x
    simp [Good, S1, S2, U, W]
  have hu := card_union_add_card_inter S1 S2
  have hsd : (univ \ (S1 ∪ S2)).card + (S1 ∪ S2).card = Fintype.card F ^ (m + 1) := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ_vec]
  have hfin : Fintype.card F ^ (m + 1) + Fintype.card F ^ (m - 1) ≤
      (Good (m + 1) m (by omega) f).card + 2 * Fintype.card F ^ m := by
    rw [hG]; omega
  have := (Nat.cast_le (α := ℝ)).2 hfin
  push_cast at this
  linarith
theorem bad_mem_Z (hm : 1 ≤ m) (f : Fin m → Fin (m + 1) → F) (hf : f ∈ TT (m + 1) m (by omega))
    (hUW : Submodule.span F (Set.range f) = Submodule.span F (Set.range (gg (m + 1) m (by omega) f))) :
    (∀ i, f i (Fin.last m) = 0) ∧ f ≠ 0 := by
  classical
  simp only [TT, mem_filter, mem_univ, true_and] at hf
  set U := Submodule.span F (Set.range f) with hU
  set E := Submodule.span F (Set.range (fun i : Fin m => ee (F := F) (m + 1) (Fin.castLE (by omega) i)))
    with hE
  have hEU : E ≤ U := by
    rw [hE, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : f i ∈ U := Submodule.subset_span ⟨i, rfl⟩
    have h2 : gg (m + 1) m (by omega) f i ∈ U := by
      rw [hUW]; exact Submodule.subset_span ⟨i, rfl⟩
    have : ee (F := F) (m + 1) (Fin.castLE (by omega) i) = f i + gg (m + 1) m (by omega) f i := by
      simp [gg]
    show ee (F := F) (m + 1) (Fin.castLE (by omega) i) ∈ U
    rw [this]
    exact U.add_mem h1 h2
  have hli : LinearIndependent F (fun i : Fin m => ee (F := F) (m + 1) (Fin.castLE (by omega) i)) := by
    have := (Pi.basisFun F (Fin (m + 1))).linearIndependent
    have h2 := this.comp (Fin.castLE (by omega : m ≤ m + 1)) (Fin.castLE_injective _)
    convert h2 using 1
    funext i
    simp [ee, Pi.basisFun_apply]
  have hfE : Module.finrank F E = m := by rw [hE, finrank_span_eq_card hli, Fintype.card_fin]
  have hfU : Module.finrank F U = m := by rw [hU, finrank_span_eq_card hf.1, Fintype.card_fin]
  have hEU' : E = U := Submodule.eq_of_le_of_finrank_eq hEU (by rw [hfE, hfU])
  have hEL : ∀ v ∈ E, v (Fin.last m) = 0 := by
    intro v hv
    rw [hE] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp only [ee]
      rw [Pi.single_apply, if_neg]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  refine ⟨fun i => hEL _ (hEU' ▸ Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  intro h0
  exact hf.1.ne_zero ⟨0, by omega⟩ (congrFun h0 _)
end LastColumn
section Beta
theorem card_Z_le (m : ℕ) :
    (univ.filter (fun f : Fin m → Fin (m + 1) → F => ∀ i, f i (Fin.last m) = 0)).card ≤
      Fintype.card F ^ (m * m) := by
  classical
  calc _ ≤ (univ : Finset (Fin m → Fin m → F)).card := by
        apply card_le_card_of_injOn (fun f => fun i j => f i (Fin.castSucc j))
        · intro f _; simp
        · intro f hf g hg hfg
          simp only [coe_filter, mem_univ, true_and] at hf hg
          funext i j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [hf i, hg i]
          · exact congrFun (congrFun hfg i) j'
    _ = _ := by simp [Fintype.card_fun, pow_mul]
noncomputable def gfun (m : ℕ) : ℝ := ∏ j ∈ range m, (1 - (2 : ℝ) ^ j / 2 ^ m)
theorem gfun_succ (m : ℕ) : gfun (m + 1) = gfun m * (1 - 1 / 2 ^ (m + 1)) := by
  unfold gfun
  rw [prod_range_succ']
  congr 1
  · apply prod_congr rfl
    intro j _
    rw [pow_succ, pow_succ]
    field_simp
theorem gfun_nonneg_le (m : ℕ) : 0 ≤ gfun m ∧ gfun m ≤ 1 := by
  unfold gfun
  constructor
  · apply prod_nonneg
    intro j hj
    simp only [mem_range] at hj
    have : (2:ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj.le
    rw [sub_nonneg, div_le_one (by positivity)]
    exact this
  · apply prod_le_one
    · intro j hj
      simp only [mem_range] at hj
      have : (2:ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj.le
      rw [sub_nonneg, div_le_one (by positivity)]
      exact this
    · intro j _
      have : 0 ≤ (2:ℝ) ^ j / 2 ^ m := by positivity
      linarith
theorem gfun_key (m : ℕ) (hm : 2 ≤ m) : (1 : ℝ) / 8 ≤ gfun m - 1 / 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp [gfun, prod_range_succ]; norm_num
  | succ k hk ih =>
    rw [gfun_succ]
    have hg := gfun_nonneg_le k
    have hp : (0 : ℝ) < 1 / 2 ^ (k + 1) := by positivity
    have e : (1 : ℝ) / 2 ^ k = 2 * (1 / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp
    rw [e] at ih
    nlinarith
theorem factor_cmp (m j : ℕ) (hj : j < m) :
    1 - (2 : ℝ) ^ j / 2 ^ m ≤
      ((Fintype.card F : ℝ) ^ (m + 1) - 2 * (Fintype.card F : ℝ) ^ j) / (Fintype.card F : ℝ) ^ (m + 1) := by
  have hq := q_ge_two (F := F)
  have hQ : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  obtain ⟨d, hd⟩ : ∃ d, m + 1 = j + d := ⟨m + 1 - j, by omega⟩
  have hd2 : (2 : ℝ) ^ d ≤ (Fintype.card F : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) hq d
  rw [sub_div, div_self (by positivity), sub_le_sub_iff_left]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : (Fintype.card F : ℝ) ^ (m + 1) = (Fintype.card F : ℝ) ^ j * (Fintype.card F : ℝ) ^ d := by
    rw [hd, pow_add]
  have e2 : (2 : ℝ) * 2 ^ m = 2 ^ j * 2 ^ d := by rw [← pow_succ', ← pow_add, hd]
  rw [e1]
  have h3 : 0 < (2 : ℝ) ^ j * (Fintype.card F : ℝ) ^ j := by positivity
  calc 2 * (Fintype.card F : ℝ) ^ j * 2 ^ m = (2 ^ j * (Fintype.card F : ℝ) ^ j) * 2 ^ d := by
        rw [mul_comm 2, mul_assoc, e2]; ring
    _ ≤ (2 ^ j * (Fintype.card F : ℝ) ^ j) * (Fintype.card F : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hd2 h3.le
    _ = _ := by ring
theorem key_real (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / 8 ≤ (∏ j ∈ range m, ((Fintype.card F : ℝ) ^ (m + 1) - 2 * (Fintype.card F : ℝ) ^ j)
      - ((Fintype.card F : ℝ) ^ (m * m) - 1)) / (Fintype.card F : ℝ) ^ (m * (m + 1)) := by
  have hq := q_ge_two (F := F)
  set Q : ℝ := (Fintype.card F : ℝ) with hQdef
  have hQ : 0 < Q := by linarith
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    simp only [range_one, prod_singleton, pow_zero, mul_one, one_mul]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have hsplit : (∏ j ∈ range m, (Q ^ (m + 1) - 2 * Q ^ j) - (Q ^ (m * m) - 1)) / Q ^ (m * (m + 1)) =
        (∏ j ∈ range m, ((Q ^ (m + 1) - 2 * Q ^ j) / Q ^ (m + 1))) - (Q ^ (m * m) - 1) / Q ^ (m * (m + 1)) := by
      rw [sub_div, prod_div_distrib, prod_const, card_range, ← pow_mul, mul_comm (m + 1) m]
    rw [hsplit]
    have hP : gfun m ≤ ∏ j ∈ range m, ((Q ^ (m + 1) - 2 * Q ^ j) / Q ^ (m + 1)) := by
      unfold gfun
      apply prod_le_prod
      · intro j hj
        simp only [mem_range] at hj
        have : (2:ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj.le
        rw [sub_nonneg, div_le_one (by positivity)]
        exact this
      · intro j hj
        exact factor_cmp m j (by simpa using hj)
    have hR : (Q ^ (m * m) - 1) / Q ^ (m * (m + 1)) ≤ 1 / 2 ^ m := by
      have e : Q ^ (m * (m + 1)) = Q ^ (m * m) * Q ^ m := by rw [← pow_add]; ring_nf
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2m : (2 : ℝ) ^ m ≤ Q ^ m := pow_le_pow_left₀ (by norm_num) hq m
      have hpos : 0 < Q ^ (m * m) := by positivity
      have h2p : (0:ℝ) < 2 ^ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2m hpos.le]
    have := gfun_key m h
    linarith
theorem gg_full (n : ℕ) (R : Matrix (Fin n) (Fin n) F) :
    gg n n le_rfl (R : Fin n → Fin n → F) = fun i => (1 - R) i := by
  funext i j
  simp only [gg, ee, Matrix.sub_apply, Matrix.one_apply, Pi.single_apply, Pi.sub_apply]
  have : Fin.castLE le_rfl i = i := Fin.ext rfl
  rw [this]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem filter_beta_card (n : ℕ)
    [DecidablePred (fun R : Matrix (Fin n) (Fin n) F => IsUnit R ∧ IsUnit (1 - R))] :
    (univ.filter (fun R : Matrix (Fin n) (Fin n) F => IsUnit R ∧ IsUnit (1 - R))).card =
      (TT (F := F) n n le_rfl).card := by
  classical
  unfold TT
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquiv Matrix.of.symm (fun R => ?_))
  have := gg_full n R
  show _ ↔ LinearIndependent F (R : Fin n → Fin n → F) ∧ LinearIndependent F (gg n n le_rfl (R : Fin n → Fin n → F))
  rw [this]
  exact and_congr Matrix.linearIndependent_rows_iff_isUnit.symm
    Matrix.linearIndependent_rows_iff_isUnit.symm
theorem betaN_ge (n : ℕ) (hn : 2 ≤ n) : (1 : ℝ) / 32 ≤ betaN n F := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hq := q_ge_two (F := F)
  set Q : ℝ := (Fintype.card F : ℝ) with hQdef
  have hQ : 0 < Q := by linarith
  unfold betaN unifProb
  rw [filter_beta_card, card_matrix, card_TT_succ (m + 1) m le_rfl]
  set T := TT (F := F) (m + 1) m (by omega)
  set A := T.filter (fun f => Submodule.span F (Set.range f) ≠
    Submodule.span F (Set.range (gg (m + 1) m (by omega) f)))
  set B := T.filter (fun f => ¬ (Submodule.span F (Set.range f) ≠
    Submodule.span F (Set.range (gg (m + 1) m (by omega) f))))
  have hAB : A.card + B.card = T.card := card_filter_add_card_filter_not _
  have hBZ : B ⊆ (univ.filter (fun f : Fin m → Fin (m + 1) → F => ∀ i, f i (Fin.last m) = 0)).erase 0 := by
    intro f hf
    simp only [B, mem_filter, not_not] at hf
    obtain ⟨h1, h2⟩ := bad_mem_Z m hm f hf.1 hf.2
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨h2, h1⟩
  have hB : B.card + 1 ≤ Fintype.card F ^ (m * m) := by
    have h1 := card_le_card hBZ
    have h0 : (0 : Fin m → Fin (m + 1) → F) ∈ univ.filter (fun f : Fin m → Fin (m + 1) → F => ∀ i, f i (Fin.last m) = 0) := by
      simp
    rw [card_erase_of_mem h0] at h1
    have h2 := card_Z_le (F := F) m
    have h3 : 0 < (univ.filter (fun f : Fin m → Fin (m + 1) → F => ∀ i, f i (Fin.last m) = 0)).card :=
      card_pos.2 ⟨0, h0⟩
    omega
  set c1 : ℝ := Q ^ (m + 1) - 2 * Q ^ m + Q ^ (m - 1) with hc1
  have hc1q : Q ^ (m + 1) / 4 ≤ c1 := by
    have e1 : Q ^ (m + 1) = Q ^ (m - 1) * Q ^ 2 := by rw [← pow_add]; congr 1; omega
    have e2 : Q ^ m = Q ^ (m - 1) * Q := by rw [← pow_succ]; congr 1; omega
    rw [hc1, e1, e2]
    have hp : 0 < Q ^ (m - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (0:ℝ) ≤ (Q - 2) ^ 2 + 2 * (Q - 2) by nlinarith) hp.le]
  have hsum : (A.card : ℝ) * c1 ≤ ∑ f ∈ T, ((Good (F := F) (m + 1) m (by omega) f).card : ℝ) := by
    calc (A.card : ℝ) * c1 = ∑ f ∈ A, c1 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ A, ((Good (F := F) (m + 1) m (by omega) f).card : ℝ) := by
          apply sum_le_sum
          intro f hf
          simp only [A, mem_filter] at hf
          exact good_last_refined m hm f hf.1 hf.2
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro _ _ _; positivity
  have hTlb := card_TT_lb (F := F) (m + 1) m (by omega)
  have hAlb : ∏ j ∈ range m, (Q ^ (m + 1) - 2 * Q ^ j) - (Q ^ (m * m) - 1) ≤ (A.card : ℝ) := by
    have : (A.card : ℝ) + B.card = T.card := by exact_mod_cast hAB
    have hB' : (B.card : ℝ) + 1 ≤ Q ^ (m * m) := by rw [hQdef]; exact_mod_cast hB
    linarith
  have hkey := key_real (F := F) m hm
  set P := ∏ j ∈ range m, (Q ^ (m + 1) - 2 * Q ^ j) - (Q ^ (m * m) - 1)
  have hD : (0:ℝ) < Q ^ (m * (m + 1)) := by positivity
  have hPpos : Q ^ (m * (m + 1)) / 8 ≤ P := by
    rw [le_div_iff₀ hD] at hkey; linarith
  have hc1pos : 0 ≤ c1 := le_trans (by positivity) hc1q
  have hmain : P * c1 ≤ ∑ f ∈ T, ((Good (F := F) (m + 1) m (by omega) f).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hAlb hc1pos) hsum
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have e : Q ^ ((m + 1) * (m + 1)) = Q ^ (m * (m + 1)) * Q ^ (m + 1) := by rw [← pow_add]; ring_nf
  rw [e]
  have h1 : Q ^ (m * (m + 1)) / 8 * (Q ^ (m + 1) / 4) ≤ P * c1 :=
    mul_le_mul hPpos hc1q (by positivity) (le_trans (by positivity) hPpos)
  linarith
end Beta
section Event
theorem boole_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℕ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem sum_isUnit_shift (n : ℕ) (X : Matrix (Fin n) (Fin n) F)
    [DecidablePred (fun A : Matrix (Fin n) (Fin n) F => IsUnit A)] :
    (∑ A : Matrix (Fin n) (Fin n) F, if IsUnit (A - X) then (1 : ℕ) else 0) =
      (univ.filter (fun A : Matrix (Fin n) (Fin n) F => IsUnit A)).card := by
  classical
  rw [card_filter]
  exact Fintype.sum_equiv (Equiv.subRight X) _ _ (fun A => by simp)
open Classical in
theorem event_card (n : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    ((univ.filter (fun ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
        Matrix (Fin n) (Fin n) F => EventE B C ω.1 ω.2.1 ω.2.2)).card : ℕ) =
      (univ.filter (fun R : Matrix (Fin n) (Fin n) F => IsUnit R ∧ IsUnit (1 - R))).card *
        (univ.filter (fun A : Matrix (Fin n) (Fin n) F => IsUnit A)).card ^ 2 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have : ∀ R A A' : Matrix (Fin n) (Fin n) F,
      (if EventE B C R A A' then (1 : ℕ) else 0) =
        (if IsUnit R ∧ IsUnit (1 - R) then 1 else 0) *
          ((if IsUnit (A - B * R * C) then 1 else 0) * (if IsUnit (A' - B * (1 - R) * C) then 1 else 0)) := by
    intro R A A'
    unfold EventE schurS schurS'
    rw [← boole_and, ← boole_and]
    congr 1
    exact propext (by tauto)
  simp only [this, ← mul_sum, ← sum_mul, sum_isUnit_shift]
  rw [← card_filter]
  ring
theorem event_prob_eq (n : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    unifProb (fun ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
        Matrix (Fin n) (Fin n) F => EventE B C ω.1 ω.2.1 ω.2.2) = betaN n F * gammaN n F ^ 2 := by
  classical
  rw [← unifProb_isUnit]
  unfold betaN unifProb
  rw [event_card]
  simp only [Fintype.card_prod]
  have hM : (0 : ℝ) < Fintype.card (Matrix (Fin n) (Fin n) F) := by
    exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
  congr
theorem event_prob_ge (n : ℕ) (hn : 2 ≤ n) : (1 : ℝ) / 512 ≤ betaN n F * gammaN n F ^ 2 := by
  have h1 := betaN_ge (F := F) n hn
  have h2 := quarter_le_gammaN (F := F) n
  have h3 : (1:ℝ)/16 ≤ gammaN n F ^ 2 := by nlinarith
  nlinarith
end Event
end ZamirInversion581.Mult.FAO23
open ZamirInversion581.Mult in
theorem ZamirInversion581.Mult.ZI.FAO.event_probability (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (hn : 2 ≤ n)
    (B C : Matrix (Fin n) (Fin n) F) :
    unifProb (fun ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
        Matrix (Fin n) (Fin n) F => EventE B C ω.1 ω.2.1 ω.2.2) =
      betaN n F * gammaN n F ^ 2 ∧
    (1 : ℝ) / 512 ≤ betaN n F * gammaN n F ^ 2 :=
  ⟨ZamirInversion581.Mult.FAO23.event_prob_eq n B C, ZamirInversion581.Mult.FAO23.event_prob_ge n hn⟩
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FAO
open ZamirInversion581.Mult ZamirInversion581.Mult.ZI Matrix
section General
variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
lemma Ex_unif_prod (g : α × β → ℝ) :
    Ex (PMF.uniformOfFintype (α × β)) g =
      Ex (PMF.uniformOfFintype α) (fun a => Ex (PMF.uniformOfFintype β) (fun b => g (a, b))) := by
  simp only [Ex_uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, Finset.sum_div,
    div_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
lemma unifMean_eq (g : α → ℝ) : unifMean g = Ex (PMF.uniformOfFintype α) g := by
  rw [Ex_uniform]; rfl
open Classical in
lemma unifProb_eq (p : α → Prop) :
    unifProb p = Ex (PMF.uniformOfFintype α) (fun a => if p a then 1 else 0) := by
  rw [Ex_uniform, unifProb, Finset.sum_boole]
lemma toReal_le_one' (p : PMF α) (x : α) : (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p x)
end General
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
open Classical in
noncomputable def pE (n : ℕ) (B C : Matrix (Fin n) (Fin n) F) : ℝ :=
  Ex (unifM n n) fun R => Ex (unifM n n) fun A => Ex (unifM n n) fun A' =>
    if EventE B C R A A' then 1 else 0
noncomputable def fB (J : InversionOracle F) (n : ℕ) (B C : Matrix (Fin n) (Fin n) F) : ℝ :=
  Ex (unifM n n) fun R => Ex (unifM n n) fun A => Ex (unifM n n) fun A' =>
    idealFailureOnE J B C R A A'
lemma pE_ge (n : ℕ) (hn : 2 ≤ n) (B C : Matrix (Fin n) (Fin n) F) : 1 / 512 ≤ pE n B C := by
  have h := FAO.event_probability F n hn B C
  rw [h.1.symm] at h
  have e : pE n B C = unifProb (fun ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F => EventE B C ω.1 ω.2.1 ω.2.2) := by
    rw [unifProb_eq, Ex_unif_prod]
    unfold pE unifM
    refine congrArg _ (funext fun R => ?_)
    rw [Ex_unif_prod]
  rw [e]; exact h.2
lemma callCorrect_mem (J : InversionOracle F) (m : ℕ) (Y : Matrix (Fin m) (Fin m) F) :
    0 ≤ callCorrect J m Y ∧ callCorrect J m Y ≤ 1 :=
  ⟨FAO22L.callCorrect_nonneg J m Y, FAO22L.callCorrect_le_one J m Y⟩
lemma prod_mem (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
lemma idealFailure_nonneg (J : InversionOracle F) {n : ℕ} (B C R A A' : Matrix (Fin n) (Fin n) F) :
    0 ≤ idealFailureOnE J B C R A A' := by
  unfold idealFailureOnE
  split_ifs
  · have := prod_mem _ _ (prod_mem _ _ (prod_mem _ _ (prod_mem _ _ (prod_mem _ _
      (callCorrect_mem J n R) (callCorrect_mem J n (1 - R)))
      (callCorrect_mem J (2 * n) (idealM B C R A)))
      (callCorrect_mem J (2 * n) (idealM' B C R A'))) (callCorrect_mem J n (schurS B C R A)⁻¹))
      (callCorrect_mem J n (schurS' B C R A')⁻¹)
    linarith [this.2]
  · exact le_refl _
lemma fB_nonneg (J : InversionOracle F) (n : ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    0 ≤ fB J n B C :=
  Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => idealFailure_nonneg J _ _ _ _ _
lemma ind_nonneg {α : Type*} (p : α → Prop) [DecidablePred p] (a : α) :
    (0 : ℝ) ≤ if p a then 1 else 0 := by split_ifs <;> norm_num
lemma inner_ge (J : InversionOracle F) {n : ℕ} (B C R A A' : Matrix (Fin n) (Fin n) F)
    (hE : EventE B C R A A') :
    callCorrect J (2 * n) (idealM B C R A) * callCorrect J (2 * n) (idealM' B C R A') *
      callCorrect J n (schurS B C R A)⁻¹ * callCorrect J n (schurS' B C R A')⁻¹ ≤
    Ex (J (2 * n) (blockMat A B C R⁻¹)) (fun G => Ex (J n (upperLeft G)) (fun Hi =>
      Ex (J (2 * n) (blockMat A' B C (1 - R)⁻¹)) (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
        if A + A' - Hi - Hi' = B * C then 1 else 0)))) := by
  obtain ⟨h1, h2, h3⟩ := FAO.ideal_identity B C R A A' hE
  simp only [idealM, idealM'] at h1 h2 h3 ⊢
  unfold callCorrect
  rw [← h1, ← h2]
  set M := blockMat A B C R⁻¹ with hM
  set M' := blockMat A' B C (1 - R)⁻¹ with hM'
  set G0 := M⁻¹ with hG0
  set G0' := M'⁻¹ with hG0'
  have e4 := Ex_single (J n (upperLeft G0'))
    (g := fun Hi' => if A + A' - (upperLeft G0)⁻¹ - Hi' = B * C then (1 : ℝ) else 0)
    (fun _ => ind_nonneg _ _) ((upperLeft G0')⁻¹)
  beta_reduce at e4
  rw [if_pos h3, mul_one] at e4
  have e3 := Ex_single (J (2 * n) M')
    (g := fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
      if A + A' - (upperLeft G0)⁻¹ - Hi' = B * C then (1 : ℝ) else 0))
    (fun _ => Ex_nonneg _ fun _ => ind_nonneg _ _) G0'
  beta_reduce at e3
  have e2 := Ex_single (J n (upperLeft G0))
    (g := fun Hi => Ex (J (2 * n) M') (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
      if A + A' - Hi - Hi' = B * C then (1 : ℝ) else 0)))
    (fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => ind_nonneg _ _) ((upperLeft G0)⁻¹)
  beta_reduce at e2
  have e1 := Ex_single (J (2 * n) M)
    (g := fun G => Ex (J n (upperLeft G)) (fun Hi => Ex (J (2 * n) M') (fun G' =>
      Ex (J n (upperLeft G')) (fun Hi' => if A + A' - Hi - Hi' = B * C then (1 : ℝ) else 0))))
    (fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => ind_nonneg _ _) G0
  beta_reduce at e1
  have n1 : 0 ≤ (J (2 * n) M G0).toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ (J (2 * n) M' G0').toReal := ENNReal.toReal_nonneg
  have n3 : 0 ≤ (J n (upperLeft G0) (upperLeft G0)⁻¹).toReal := ENNReal.toReal_nonneg
  calc (J (2 * n) M G0).toReal * (J (2 * n) M' G0').toReal *
        (J n (upperLeft G0) (upperLeft G0)⁻¹).toReal * (J n (upperLeft G0') (upperLeft G0')⁻¹).toReal
      = (J (2 * n) M G0).toReal * ((J n (upperLeft G0) (upperLeft G0)⁻¹).toReal *
        ((J (2 * n) M' G0').toReal * (J n (upperLeft G0') (upperLeft G0')⁻¹).toReal)) := by ring
    _ ≤ (J (2 * n) M G0).toReal * ((J n (upperLeft G0) (upperLeft G0)⁻¹).toReal *
        ((J (2 * n) M' G0').toReal * Ex (J n (upperLeft G0')) (fun Hi' =>
          if A + A' - (upperLeft G0)⁻¹ - Hi' = B * C then (1 : ℝ) else 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left e4 n2) n3) n1
    _ ≤ (J (2 * n) M G0).toReal * ((J n (upperLeft G0) (upperLeft G0)⁻¹).toReal *
        Ex (J (2 * n) M') (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
          if A + A' - (upperLeft G0)⁻¹ - Hi' = B * C then (1 : ℝ) else 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 n3) n1
    _ ≤ (J (2 * n) M G0).toReal * Ex (J n (upperLeft G0)) (fun Hi => Ex (J (2 * n) M') (fun G' =>
          Ex (J n (upperLeft G')) (fun Hi' => if A + A' - Hi - Hi' = B * C then (1 : ℝ) else 0))) :=
        mul_le_mul_of_nonneg_left e2 n1
    _ ≤ _ := e1
open Classical in
lemma pointwise_ge (J : InversionOracle F) {n : ℕ} (B C R A A' : Matrix (Fin n) (Fin n) F) :
    (if EventE B C R A A' then (1 : ℝ) else 0) - idealFailureOnE J B C R A A' ≤
      callCorrect J n R * (callCorrect J n (1 - R) *
      Ex (J (2 * n) (blockMat A B C R⁻¹)) (fun G => Ex (J n (upperLeft G)) (fun Hi =>
      Ex (J (2 * n) (blockMat A' B C (1 - R)⁻¹)) (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
        if A + A' - Hi - Hi' = B * C then 1 else 0))))) := by
  have c1 := callCorrect_mem J n R
  have c2 := callCorrect_mem J n (1 - R)
  have hnn : 0 ≤ Ex (J (2 * n) (blockMat A B C R⁻¹)) (fun G => Ex (J n (upperLeft G)) (fun Hi =>
      Ex (J (2 * n) (blockMat A' B C (1 - R)⁻¹)) (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
        if A + A' - Hi - Hi' = B * C then (1 : ℝ) else 0)))) :=
    Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ =>
      ind_nonneg _ _
  unfold idealFailureOnE
  by_cases hE : EventE B C R A A'
  · rw [if_pos hE, if_pos hE]
    have hi := inner_ge J B C R A A' hE
    have : callCorrect J n R * callCorrect J n (1 - R) *
        callCorrect J (2 * n) (idealM B C R A) * callCorrect J (2 * n) (idealM' B C R A') *
        callCorrect J n (schurS B C R A)⁻¹ * callCorrect J n (schurS' B C R A')⁻¹ =
        callCorrect J n R * (callCorrect J n (1 - R) *
        (callCorrect J (2 * n) (idealM B C R A) * callCorrect J (2 * n) (idealM' B C R A') *
        callCorrect J n (schurS B C R A)⁻¹ * callCorrect J n (schurS' B C R A')⁻¹)) := by ring
    rw [sub_sub_cancel, this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi c2.1) c1.1
  · rw [if_neg hE, if_neg hE, sub_zero]
    exact mul_nonneg c1.1 (mul_nonneg c2.1 hnn)
open Classical in
lemma schur_bound (J : InversionOracle F) {n : ℕ} (hn : 2 ≤ n) (B C : Matrix (Fin n) (Fin n) F) :
    1 / 512 - fB J n B C ≤ (schurTrial J n B C (B * C)).toReal := by
  have hp := pE_ge n hn B C
  rw [← Ex_ind]
  suffices h : pE n B C - fB J n B C ≤
      Ex (schurTrial J n B C) (fun Q => if Q = B * C then 1 else 0) by linarith
  unfold pE fB
  rw [← Ex_sub]
  simp only [schurTrial, Ex_bind, Ex_map]
  refine Ex_mono _ fun R => ?_
  have hA : ∀ D D' : Matrix (Fin n) (Fin n) F, 0 ≤ Ex (unifM n n) fun A => Ex (unifM n n) fun A' =>
      Ex (J (2 * n) (blockMat A B C D)) (fun G => Ex (J n (upperLeft G)) (fun Hi =>
      Ex (J (2 * n) (blockMat A' B C D')) (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
        if A + A' - Hi - Hi' = B * C then (1 : ℝ) else 0)))) := fun D D' =>
    Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => Ex_nonneg _ fun _ =>
      Ex_nonneg _ fun _ => Ex_nonneg _ fun _ => ind_nonneg _ _
  have s2 := Ex_single (J n (1 - R)) (fun D' => hA R⁻¹ D') (1 - R)⁻¹
  have s1 := Ex_single (J n R) (fun D => Ex_nonneg (J n (1 - R)) fun D' => hA D D') R⁻¹
  beta_reduce at s1 s2
  have c1 : 0 ≤ (J n R R⁻¹).toReal := ENNReal.toReal_nonneg
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left s2 c1) s1)
  have key : ∀ A A' : Matrix (Fin n) (Fin n) F,
      (if EventE B C R A A' then (1 : ℝ) else 0) - idealFailureOnE J B C R A A' ≤
      (J n R R⁻¹).toReal * ((J n (1 - R) (1 - R)⁻¹).toReal *
      Ex (J (2 * n) (blockMat A B C R⁻¹)) (fun G => Ex (J n (upperLeft G)) (fun Hi =>
      Ex (J (2 * n) (blockMat A' B C (1 - R)⁻¹)) (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
        if A + A' - Hi - Hi' = B * C then 1 else 0))))) := fun A A' => pointwise_ge J B C R A A'
  calc _ = Ex (unifM n n) fun A => Ex (unifM n n) fun A' =>
        (if EventE B C R A A' then (1 : ℝ) else 0) - idealFailureOnE J B C R A A' := by
        simp only [Ex_sub]
    _ ≤ Ex (unifM n n) fun A => Ex (unifM n n) fun A' =>
        (J n R R⁻¹).toReal * ((J n (1 - R) (1 - R)⁻¹).toReal *
        Ex (J (2 * n) (blockMat A B C R⁻¹)) (fun G => Ex (J n (upperLeft G)) (fun Hi =>
        Ex (J (2 * n) (blockMat A' B C (1 - R)⁻¹)) (fun G' => Ex (J n (upperLeft G')) (fun Hi' =>
          if A + A' - Hi - Hi' = B * C then 1 else 0))))) :=
        Ex_mono _ fun A => Ex_mono _ fun A' => key A A'
    _ = _ := by simp only [Ex_mul_left]
lemma pairIter_eq (J : InversionOracle F) (n dO : ℕ) (B C : Matrix (Fin n) (Fin n) F) (k : ℕ)
    (o : Option (Matrix (Fin n) (Fin n) F)) :
    pairIter J n dO B C k o = iterG (pairTrial J n dO B C) k o := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    simp only [pairIter, iterG]
    rw [show pairIter J n dO B C k = iterG (pairTrial J n dO B C) k from funext ih]
lemma pair_bound (J : InversionOracle F) {n : ℕ} (hn : 2 ≤ n) (L dO : ℕ)
    (B C : Matrix (Fin n) (Fin n) F) :
    1 - ((511 / 512) ^ L + L * fB J n B C) - L * (1 / 2) ^ dO ≤
      (pairProc J n L dO B C (B * C)).toReal := by
  have hT : pairTrial J n dO B C = vtrial (schurTrial J n B C) (fun Q => freiv B C Q dO) := rfl
  set s := (schurTrial J n B C (B * C)).toReal with hs
  have hs1 : s ≤ 1 := toReal_le_one' _ _
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hN := vtrial_none (schurTrial J n B C) (fun Q => freiv B C Q dO) (B * C) (freiv_self B C dO)
  have hB := vtrial_bad (schurTrial J n B C) (fun Q => freiv B C Q dO) (B * C) ((1 / 2) ^ dO)
    (by positivity) (fun P hP => freiv_ne B C P hP dO)
  have hit := iter_main _ (B * C) (1 - s) ((1 / 2) ^ dO) (by linarith) (by linarith) hN hB L
  have hsb := schur_bound J hn B C
  have hpow := pow_le_pow_add (1 - s) (511 / 512) (fB J n B C) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (fB_nonneg J n B C) (by linarith) L
  have hproc : Ex (iterG (vtrial (schurTrial J n B C) (fun Q => freiv B C Q dO)) L none)
      (indT (B * C)) ≤ (pairProc J n L dO B C (B * C)).toReal := by
    rw [← Ex_ind, pairProc, Ex_map, pairIter_eq, hT]
    refine Ex_mono _ fun o => ?_
    cases o with
    | none => simp only [indT]; simp; split_ifs <;> norm_num
    | some P =>
      by_cases h : P = B * C
      · simp [indT, h]
      · simp [indT, h]
  linarith
end ZamirInversion581.Mult.ZI.FAO
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FAO
open ZamirInversion581.Mult ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def Pdist (J : InversionOracle F) (n L dO : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    PMF (Matrix (Fin n) (Fin n) F) :=
  (unifM n n).bind fun U => (unifM n n).bind fun V =>
  (pairProc J n L dO (X + U) (Y + V)).bind fun Q1 => (pairProc J n L dO (X + U) V).bind fun Q2 =>
  (pairProc J n L dO U (Y + V)).bind fun Q3 => (pairProc J n L dO U V).bind fun Q4 =>
    PMF.pure (Q1 - Q2 - Q3 + Q4)
lemma attempt_eq (J : InversionOracle F) (n L dO dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    attempt J n L dO dF X Y = vtrial (Pdist J n L dO X Y) (fun P => freiv X Y P dF) := by
  simp only [attempt, vtrial, Pdist, PMF.bind_bind, PMF.pure_bind]
lemma four_ind {n : ℕ} (X Y U V Q1 Q2 Q3 Q4 : Matrix (Fin n) (Fin n) F) :
    (if Q1 = (X + U) * (Y + V) then (1 : ℝ) else 0) + (if Q2 = (X + U) * V then 1 else 0) +
      (if Q3 = U * (Y + V) then 1 else 0) + (if Q4 = U * V then 1 else 0) - 3 ≤
      if Q1 - Q2 - Q3 + Q4 = X * Y then 1 else 0 := by
  by_cases hall : Q1 = (X + U) * (Y + V) ∧ Q2 = (X + U) * V ∧ Q3 = U * (Y + V) ∧ Q4 = U * V
  · obtain ⟨h1, h2, h3, h4⟩ := hall
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4,
      if_pos (by rw [h1, h2, h3, h4]; noncomm_ring)]
    norm_num
  · have h0 : (0 : ℝ) ≤ if Q1 - Q2 - Q3 + Q4 = X * Y then 1 else 0 := by
      split_ifs <;> norm_num
    have i1 : (if Q1 = (X + U) * (Y + V) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have i2 : (if Q2 = (X + U) * V then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have i3 : (if Q3 = U * (Y + V) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have i4 : (if Q4 = U * V then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    rcases not_and_or.1 hall with h | hall
    · rw [if_neg h]; linarith
    rcases not_and_or.1 hall with h | hall
    · rw [if_neg h]; linarith
    rcases not_and_or.1 hall with h | h
    · rw [if_neg h]; linarith
    · rw [if_neg h]; linarith
lemma Pdist_ge (J : InversionOracle F) {n : ℕ} (L dO : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    Ex (unifM n n) (fun U => Ex (unifM n n) (fun V =>
      (pairProc J n L dO (X + U) (Y + V) ((X + U) * (Y + V))).toReal +
      (pairProc J n L dO (X + U) V ((X + U) * V)).toReal +
      (pairProc J n L dO U (Y + V) (U * (Y + V))).toReal +
      (pairProc J n L dO U V (U * V)).toReal - 3)) ≤ (Pdist J n L dO X Y (X * Y)).toReal := by
  rw [← Ex_ind]
  simp only [Pdist, Ex_bind, Ex_pure]
  refine Ex_mono _ fun U => Ex_mono _ fun V => ?_
  calc _ = Ex (pairProc J n L dO (X + U) (Y + V)) (fun Q1 => Ex (pairProc J n L dO (X + U) V)
        (fun Q2 => Ex (pairProc J n L dO U (Y + V)) (fun Q3 => Ex (pairProc J n L dO U V)
        (fun Q4 => (if Q1 = (X + U) * (Y + V) then (1 : ℝ) else 0) +
          (if Q2 = (X + U) * V then 1 else 0) +
          (if Q3 = U * (Y + V) then 1 else 0) + (if Q4 = U * V then 1 else 0) - 3)))) := by
        simp only [Ex_add, Ex_sub, Ex_const, Ex_ind]
    _ ≤ _ := Ex_mono _ fun Q1 => Ex_mono _ fun Q2 => Ex_mono _ fun Q3 => Ex_mono _ fun Q4 =>
        four_ind X Y U V Q1 Q2 Q3 Q4
lemma Ex_shift {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (g : Matrix (Fin n) (Fin n) F → ℝ) :
    Ex (unifM n n) (fun U => g (X + U)) = Ex (unifM n n) g := by
  unfold unifM
  rw [Ex_uniform, Ex_uniform]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft X) g
lemma fbar_le (J : InversionOracle F) {n : ℕ} (hn : 3 ≤ n)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J (2 * n)) :
    Ex (unifM n n) (fun B => Ex (unifM n n) (fun C => fB J n B C)) ≤ 6 / 10 ^ 6 := by
  have h := FAO.lemma_2_2 F n hn J h₁ h₂
  simp only [unifMean_eq, Ex_unif_prod] at h
  unfold fB unifM
  exact h
lemma attempt_none (J : InversionOracle F) {n : ℕ} (hn : 3 ≤ n)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J (2 * n))
    (dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    Ex (attempt J n 1800 20 dF X Y) indN ≤ 1 / 4 := by
  rw [attempt_eq]
  refine le_trans (vtrial_none _ _ (X * Y) (freiv_self X Y dF)) ?_
  suffices h : 3 / 4 ≤ (Pdist J n 1800 20 X Y (X * Y)).toReal by linarith
  refine le_trans ?_ (Pdist_ge J 1800 20 X Y)
  have hn2 : 2 ≤ n := by omega
  set K : ℝ := (511 / 512) ^ 1800 + 1800 * (1 / 2) ^ 20 with hK
  have hpt : ∀ U V : Matrix (Fin n) (Fin n) F,
      1 - 4 * K - 1800 * (fB J n (X + U) (Y + V) + fB J n (X + U) V + fB J n U (Y + V) +
        fB J n U V) ≤
      (pairProc J n 1800 20 (X + U) (Y + V) ((X + U) * (Y + V))).toReal +
      (pairProc J n 1800 20 (X + U) V ((X + U) * V)).toReal +
      (pairProc J n 1800 20 U (Y + V) (U * (Y + V))).toReal +
      (pairProc J n 1800 20 U V (U * V)).toReal - 3 := by
    intro U V
    have b1 := pair_bound J hn2 1800 20 (X + U) (Y + V)
    have b2 := pair_bound J hn2 1800 20 (X + U) V
    have b3 := pair_bound J hn2 1800 20 U (Y + V)
    have b4 := pair_bound J hn2 1800 20 U V
    push_cast at b1 b2 b3 b4
    linarith
  refine le_trans ?_ (Ex_mono _ fun U => Ex_mono _ fun V => hpt U V)
  set fbar := Ex (unifM n n) (fun B => Ex (unifM n n) (fun C => fB J n B C)) with hfbar
  have a1 : Ex (unifM n n) (fun U => Ex (unifM n n) (fun V => fB J n (X + U) (Y + V))) = fbar := by
    rw [show (fun U => Ex (unifM n n) (fun V => fB J n (X + U) (Y + V))) =
      (fun U => Ex (unifM n n) (fun V => fB J n (X + U) V)) from
      funext fun U => Ex_shift Y (fun V => fB J n (X + U) V)]
    exact Ex_shift X (fun B => Ex (unifM n n) (fun V => fB J n B V))
  have a2 : Ex (unifM n n) (fun U => Ex (unifM n n) (fun V => fB J n (X + U) V)) = fbar :=
    Ex_shift X (fun B => Ex (unifM n n) (fun V => fB J n B V))
  have a3 : Ex (unifM n n) (fun U => Ex (unifM n n) (fun V => fB J n U (Y + V))) = fbar := by
    rw [show (fun U => Ex (unifM n n) (fun V => fB J n U (Y + V))) =
      (fun U => Ex (unifM n n) (fun V => fB J n U V)) from
      funext fun U => Ex_shift Y (fun V => fB J n U V)]
  have hfb := fbar_le J hn h₁ h₂
  rw [← hfbar] at hfb
  have hKle : K ≤ 1 / 25 + 1800 * (1 / 2) ^ 20 := by
    rw [hK]; exact add_le_add_left num_pow _
  simp only [Ex_add, Ex_sub, Ex_const, Ex_mul_left]
  rw [a1, a2, a3]
  have a4 : (Ex (unifM n n) fun a => Ex (unifM n n) (fB J n a)) = fbar := rfl
  rw [a4]
  norm_num at hKle hfb
  linarith
lemma attempt_bad (J : InversionOracle F) {n : ℕ} (L dO dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    Ex (attempt J n L dO dF X Y) (indB (X * Y)) ≤ (1 / 2) ^ dF := by
  rw [attempt_eq]
  exact vtrial_bad _ _ (X * Y) _ (by positivity) (fun P hP => freiv_ne X Y P hP dF)
lemma topIter_eq (J : InversionOracle F) (n L dO dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) (k : ℕ)
    (o : Option (Matrix (Fin n) (Fin n) F)) :
    topIter J n L dO dF X Y k o = iterG (attempt J n L dO dF X Y) k o := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    simp only [topIter, iterG]
    rw [show topIter J n L dO dF X Y k = iterG (attempt J n L dO dF X Y) k from funext ih]
theorem top_bound (J : InversionOracle F) (n : ℕ) (hn : 3 ≤ n)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J (2 * n))
    (A dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    1 - ((1 / 4 : ℝ) ^ A + A * (1 / 2 : ℝ) ^ dF) ≤ (topDist J n 1800 20 dF A X Y (X * Y)).toReal := by
  have hN := attempt_none J hn h₁ h₂ dF X Y
  have hB := attempt_bad J 1800 20 dF X Y
  have hit := iter_main _ (X * Y) (1 / 4) ((1 / 2) ^ dF) (by norm_num) (by norm_num) hN hB A
  have hproc : Ex (iterG (attempt J n 1800 20 dF X Y) A none) (indT (X * Y)) ≤
      (topDist J n 1800 20 dF A X Y (X * Y)).toReal := by
    rw [← Ex_ind, topDist, Ex_map, topIter_eq]
    refine Ex_mono _ fun o => ?_
    cases o with
    | none => simp only [indT]; simp; split_ifs <;> norm_num
    | some P =>
      by_cases h : P = X * Y
      · simp [indT, h]
      · simp [indT, h]
  linarith
end ZamirInversion581.Mult.ZI.FAO
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem top_success (J : InversionOracle F) (n : ℕ) (hn : 3 ≤ n)
    (h₁ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J n)
    (h₂ : 1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess J (2 * n))
    (A dF : ℕ) (X Y : Matrix (Fin n) (Fin n) F) :
    1 - ((1 / 4 : ℝ) ^ A + A * (1 / 2 : ℝ) ^ dF) ≤ (topDist J n 1800 20 dF A X Y (X * Y)).toReal :=
  FAO.top_bound J n hn h₁ h₂ A dF X Y
end ZamirInversion581.Mult.ZI
end


