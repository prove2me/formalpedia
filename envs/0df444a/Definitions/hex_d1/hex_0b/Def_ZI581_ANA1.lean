-- Prove2me | Definitions.hex_d1.hex_0b.Def_ZI581_ANA1
-- name    : ZI581_ANA1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:27:42.002106+00:00
-- url     : https://prove2.me/theorems/d10b85e4-3ba1-4398-8391-b7ee92413611
-- title:
--   Zamir reduction library: ANA1
-- statement:
--   Library chunk with counting facts used in Section 2: the number of invertible $n\times n$ matrices over $\mathbb F_q$, $\gamma_n\ge 1/4$, the probability bounds behind Lemma 2.3, and the variance decay of the rank-one random walk (Lemma 2.4).
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_04.hex_88.Def_ZamirInversion581_Mult_SchurExecution
import Definitions.hex_f1.hex_22.Def_ZamirInversion581_Mult_RankOneWalk

section
set_option autoImplicit false
open Finset
namespace ZamirInversion581.Mult.F23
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
end ZamirInversion581.Mult.F23
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.F24
open Matrix ComplexConjugate
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem exists_psi : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 :=
  AddChar.exists_apply_ne_zero.2 one_ne_zero
theorem sum_psi_lin {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (φ : V →ₗ[F] F) (hφ : φ ≠ 0) :
    ∑ v, ψ (φ v) = 0 := by
  obtain ⟨v0, hv0⟩ : ∃ v, φ v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ (LinearMap.ext h)
  have hne : ψ.compAddMonoidHom φ.toAddMonoidHom ≠ 1 := by
    rw [AddChar.ne_one_iff]
    refine ⟨(φ v0)⁻¹ • v0, ?_⟩
    simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hv0, hψ]
  simpa using AddChar.sum_eq_zero_of_ne_one hne
def dotLin {ι : Type*} [Fintype ι] (w : ι → F) : (ι → F) →ₗ[F] F where
  toFun v := ∑ j, w j * v j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]
theorem sum_psi_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (w : ι → F) :
    ∑ v : ι → F, ψ (∑ j, w j * v j) =
      if w = 0 then (Fintype.card (ι → F) : ℂ) else 0 := by
  split_ifs with hw
  · subst hw; simp
  · have hφ : dotLin w ≠ 0 := by
      intro h
      apply hw
      funext j
      have := LinearMap.congr_fun h (Pi.single j 1)
      simpa [dotLin, Pi.single_apply] using this
    exact sum_psi_lin ψ hψ (dotLin w) hφ
def pair {n : ℕ} (H X : Matrix (Fin n) (Fin n) F) : F := ∑ i, ∑ j, H i j * X i j
def pairLin {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F →ₗ[F] F where
  toFun X := pair H X
  map_add' x y := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [pair, Finset.mul_sum, mul_left_comm]
theorem pair_comm {n : ℕ} (H X : Matrix (Fin n) (Fin n) F) : pair H X = pair X H := by
  simp [pair, mul_comm]
theorem pair_sub {n : ℕ} (H X Y : Matrix (Fin n) (Fin n) F) :
    pair H (X - Y) = pair H X - pair H Y := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]
theorem pair_zero_left {n : ℕ} (X : Matrix (Fin n) (Fin n) F) : pair 0 X = 0 := by
  simp [pair]
theorem sum_psi_pair {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (Z : Matrix (Fin n) (Fin n) F) :
    ∑ H, ψ (pair H Z) =
      if Z = 0 then (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) else 0 := by
  split_ifs with hZ
  · subst hZ; simp [pair]
  · have hφ : pairLin Z ≠ 0 := by
      intro h
      apply hZ
      ext i j
      have := LinearMap.congr_fun h (Matrix.single i j 1)
      change pair Z (Matrix.single i j 1) = 0 at this
      rw [Matrix.zero_apply, ← this]
      unfold pair
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Matrix.single_apply, Ne.symm hb]) (by simp),
        Finset.sum_eq_single j (fun b _ hb => by simp [Matrix.single_apply, Ne.symm hb]) (by simp)]
      simp
    have := sum_psi_lin ψ hψ (pairLin Z) hφ
    change ∑ v, ψ (pair Z v) = 0 at this
    calc ∑ H, ψ (pair H Z) = ∑ H, ψ (pair Z H) := Finset.sum_congr rfl fun H _ => by rw [pair_comm]
      _ = 0 := this
noncomputable def fhat {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ)
    (H : Matrix (Fin n) (Fin n) F) : ℂ :=
  ∑ X, (g X : ℂ) * ψ (-(pair H X))
theorem conj_fhat {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ)
    (H : Matrix (Fin n) (Fin n) F) :
    conj (fhat ψ g H) = ∑ Y, (g Y : ℂ) * ψ (pair H Y) := by
  unfold fhat
  rw [map_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_mul, Complex.conj_ofReal, AddChar.map_neg_eq_conj, Complex.conj_conj]
theorem parseval_complex {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (g : Matrix (Fin n) (Fin n) F → ℝ) :
    ∑ H, fhat ψ g H * conj (fhat ψ g H) =
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) * ∑ X, ((g X : ℂ)) ^ 2 := by
  have h1 : ∀ H, fhat ψ g H * conj (fhat ψ g H) =
      ∑ X, ∑ Y, (g X : ℂ) * (g Y : ℂ) * ψ (pair H (Y - X)) := by
    intro H
    rw [conj_fhat, fhat, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    rw [pair_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ X, ∑ H, ∑ Y, (g X : ℂ) * (g Y : ℂ) * ψ (pair H (Y - X)) =
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℂ) * (g X : ℂ) ^ 2 := by
    intro X
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_psi_pair ψ hψ, sub_eq_zero]
    simp [Finset.sum_ite_eq']
    ring
  simp_rw [h2, ← Finset.mul_sum]
theorem parseval {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (g : Matrix (Fin n) (Fin n) F → ℝ) :
    ∑ H, Complex.normSq (fhat ψ g H) =
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) * ∑ X, (g X) ^ 2 := by
  have h := parseval_complex ψ hψ g
  simp_rw [Complex.mul_conj] at h
  exact_mod_cast h
theorem fhat_zero {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ) :
    fhat ψ g 0 = ((∑ X, g X : ℝ) : ℂ) := by
  simp [fhat, pair_zero_left]
theorem unifVar_eq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    unifVar g = (∑ x, g x ^ 2) / (Fintype.card α : ℝ) -
      ((∑ x, g x) / (Fintype.card α : ℝ)) ^ 2 := by
  unfold unifVar unifMean
  have hN : (Fintype.card α : ℝ) ≠ 0 := by positivity
  set m := (∑ x, g x) / (Fintype.card α : ℝ) with hm
  have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := fun x => by ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hm]
  field_simp
  ring
theorem unifVar_le_mean_sq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    unifVar g ≤ (∑ x, g x ^ 2) / (Fintype.card α : ℝ) := by
  rw [unifVar_eq]; nlinarith [sq_nonneg ((∑ x, g x) / (Fintype.card α : ℝ))]
theorem var_fourier {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1)
    (g : Matrix (Fin n) (Fin n) F → ℝ) :
    (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 * unifVar g =
      ∑ H ∈ Finset.univ.erase 0, Complex.normSq (fhat ψ g H) := by
  have hp := parseval ψ hψ g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), fhat_zero, Complex.normSq_ofReal] at hp
  rw [unifVar_eq]
  have hN : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ≠ 0 := by positivity
  field_simp
  linarith
noncomputable def lam {n : ℕ} (ψ : AddChar F ℂ) (H : Matrix (Fin n) (Fin n) F) : ℂ :=
  (∑ p : (Fin n → F) × (Fin n → F), ψ (pair H (vecMulVec p.1 p.2))) /
    (Fintype.card ((Fin n → F) × (Fin n → F)) : ℂ)
theorem fhat_walk {n : ℕ} (ψ : AddChar F ℂ) (g : Matrix (Fin n) (Fin n) F → ℝ)
    (H : Matrix (Fin n) (Fin n) F) :
    fhat ψ (rankOneWalk g) H = lam ψ H * fhat ψ g H := by
  have inner : ∀ A : Matrix (Fin n) (Fin n) F,
      ∑ X, (g (X + A) : ℂ) * ψ (-(pair H X)) = ψ (pair H A) * fhat ψ g H := by
    intro A
    rw [show ∑ X, (g (X + A) : ℂ) * ψ (-(pair H X)) =
        ∑ X, (fun Y => (g Y : ℂ) * ψ (-(pair H (Y - A)))) (Equiv.addRight A X) from
        Finset.sum_congr rfl fun X _ => by simp,
      Equiv.sum_comp (Equiv.addRight A) (fun Y => (g Y : ℂ) * ψ (-(pair H (Y - A))))]
    rw [fhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [pair_sub, neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  unfold fhat rankOneWalk unifMean lam
  push_cast
  simp_rw [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, inner]
  rfl
def wv {n : ℕ} (H : Matrix (Fin n) (Fin n) F) (u : Fin n → F) : Fin n → F :=
  fun j => ∑ i, H i j * u i
theorem pair_vecMulVec {n : ℕ} (H : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    pair H (vecMulVec u v) = ∑ j, wv H u j * v j := by
  simp only [pair, wv, vecMulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring
theorem lam_eq {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (H : Matrix (Fin n) (Fin n) F) :
    lam ψ H = (((Finset.univ.filter fun u => wv H u = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n : ℝ) := by
  unfold lam
  rw [Fintype.sum_prod_type]
  simp_rw [pair_vecMulVec, sum_psi_dot ψ hψ]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hq : (Fintype.card F : ℂ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this.ne'
  push_cast
  field_simp
theorem card_ker_mul_q {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (h : Fin n → F) (i0 : Fin n)
    (hi0 : h i0 ≠ 0) :
    Fintype.card F * (Finset.univ.filter fun u : Fin n → F => ∑ i, h i * u i = 0).card =
      Fintype.card F ^ n := by
  have key : ((Fintype.card F : ℂ)) *
      ((Finset.univ.filter fun u : Fin n → F => ∑ i, h i * u i = 0).card : ℂ) =
      ∑ u : Fin n → F, ∑ t : F, ψ (t * ∑ i, h i * u i) := by
    have e : ∀ u : Fin n → F, ∑ t : F, ψ (t * ∑ i, h i * u i) =
        if (∑ i, h i * u i) = 0 then (Fintype.card F : ℂ) else 0 := by
      intro u
      split_ifs with hu
      · simp [hu]
      · have hφ : LinearMap.mulRight F (∑ i, h i * u i) ≠ 0 := by
          intro hh
          have := LinearMap.congr_fun hh 1
          simp at this
          exact hu this
        simpa using sum_psi_lin ψ hψ _ hφ
    simp_rw [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have key2 : ∑ u : Fin n → F, ∑ t : F, ψ (t * ∑ i, h i * u i) =
      ((Fintype.card F : ℂ)) ^ n := by
    rw [Finset.sum_comm]
    have e : ∀ t : F, ∑ u : Fin n → F, ψ (t * ∑ i, h i * u i) =
        if t = 0 then ((Fintype.card F : ℂ)) ^ n else 0 := by
      intro t
      have e2 : ∀ u : Fin n → F, t * ∑ i, h i * u i = ∑ i, (fun i => t * h i) i * u i := by
        intro u; simp [Finset.mul_sum, mul_assoc]
      simp_rw [e2]
      rw [sum_psi_dot ψ hψ]
      have hiff : ((fun i => t * h i) = 0) ↔ t = 0 := by
        constructor
        · intro hh
          have := congr_fun hh i0
          simp at this
          tauto
        · intro ht; subst ht; funext i; simp
      by_cases ht : t = 0
      · rw [if_pos (hiff.2 ht), if_pos ht]; simp
      · rw [if_neg (fun hh => ht (hiff.1 hh)), if_neg ht]
    simp_rw [e]
    simp
  have := key.trans key2
  exact_mod_cast this
theorem lam_bound {n : ℕ} (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) (H : Matrix (Fin n) (Fin n) F)
    (hH : H ≠ 0) :
    Complex.normSq (lam ψ H) ≤ ((Fintype.card F : ℝ) ^ 2)⁻¹ := by
  rw [lam_eq ψ hψ, Complex.normSq_ofReal]
  obtain ⟨i0, j0, hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hH (Matrix.ext hc)
  set q := Fintype.card F with hqdef
  have hq : (0 : ℝ) < q := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hsub : (Finset.univ.filter fun u => wv H u = 0).card ≤
      (Finset.univ.filter fun u : Fin n → F => ∑ i, (fun i => H i j0) i * u i = 0).card := by
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have := congr_fun hu j0
    simpa [wv] using this
  have hk := card_ker_mul_q ψ hψ (fun i => H i j0) i0 hij
  set c := (Finset.univ.filter fun u => wv H u = 0).card
  set c' := (Finset.univ.filter fun u : Fin n → F => ∑ i, (fun i => H i j0) i * u i = 0).card
  have hc : (c : ℝ) ≤ c' := by exact_mod_cast hsub
  have hk' : (q : ℝ) * c' = (q : ℝ) ^ n := by exact_mod_cast hk
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have h0 : (0 : ℝ) ≤ c / (q : ℝ) ^ n := by positivity
  have h1 : (c : ℝ) / (q : ℝ) ^ n ≤ 1 / q := by
    rw [div_le_div_iff₀ hqn hq]
    nlinarith
  have h2 : ((c : ℝ) / (q : ℝ) ^ n) * ((c : ℝ) / (q : ℝ) ^ n) ≤ (1 / q) * (1 / q) :=
    mul_le_mul h1 h1 h0 (by positivity)
  calc ((c : ℝ) / (q : ℝ) ^ n) * ((c : ℝ) / (q : ℝ) ^ n) ≤ (1 / q) * (1 / q) := h2
    _ = ((q : ℝ) ^ 2)⁻¹ := by field_simp
theorem var_walk_le {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) :
    unifVar (rankOneWalk g) ≤ ((Fintype.card F : ℝ) ^ 2)⁻¹ * unifVar g := by
  obtain ⟨ψ, hψ⟩ := exists_psi (F := F)
  have hN : (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 := by positivity
  have e1 := var_fourier ψ hψ (rankOneWalk g)
  have e2 := var_fourier ψ hψ g
  have key : ∑ H ∈ Finset.univ.erase 0, Complex.normSq (fhat ψ (rankOneWalk g) H) ≤
      ((Fintype.card F : ℝ) ^ 2)⁻¹ * ∑ H ∈ Finset.univ.erase 0, Complex.normSq (fhat ψ g H) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro H hH
    rw [fhat_walk, Complex.normSq_mul]
    exact mul_le_mul_of_nonneg_right (lam_bound ψ hψ H (Finset.ne_of_mem_erase hH))
      (Complex.normSq_nonneg _)
  rw [← e1, ← e2] at key
  have : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 * unifVar (rankOneWalk g) ≤
      (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) ^ 2 *
        (((Fintype.card F : ℝ) ^ 2)⁻¹ * unifVar g) := by linarith
  exact le_of_mul_le_mul_left this hN
theorem var_iterate_walk_le {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) (r : ℕ) :
    unifVar ((rankOneWalk (F := F) (n := n))^[r] g) ≤
      ((Fintype.card F : ℝ) ^ (2 * r))⁻¹ * unifVar g := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine (var_walk_le _).trans ?_
    have hq : (0 : ℝ) < ((Fintype.card F : ℝ) ^ 2)⁻¹ := by positivity
    calc ((Fintype.card F : ℝ) ^ 2)⁻¹ * unifVar ((rankOneWalk (F := F) (n := n))^[r] g)
        ≤ ((Fintype.card F : ℝ) ^ 2)⁻¹ * (((Fintype.card F : ℝ) ^ (2 * r))⁻¹ * unifVar g) :=
          mul_le_mul_of_nonneg_left ih hq.le
      _ = ((Fintype.card F : ℝ) ^ (2 * (r + 1)))⁻¹ * unifVar g := by
          rw [← mul_assoc, ← mul_inv, ← pow_add]; ring_nf
theorem mean_walk {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) :
    unifMean (rankOneWalk g) = unifMean g := by
  unfold unifMean rankOneWalk unifMean
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ p : (Fin n → F) × (Fin n → F),
      ∑ X, g (X + vecMulVec p.1 p.2) = ∑ X, g X := fun p =>
    Equiv.sum_comp (Equiv.addRight (vecMulVec p.1 p.2)) g
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card ((Fin n → F) × (Fin n → F)) := by positivity
  field_simp
theorem mean_iterate_walk {n : ℕ} (g : Matrix (Fin n) (Fin n) F → ℝ) (r : ℕ) :
    unifMean ((rankOneWalk (F := F) (n := n))^[r] g) = unifMean g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', mean_walk, ih]
theorem unifVar_le_of_unit {n : ℕ} (f : Matrix (Fin n) (Fin n) F → ℝ)
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) : unifVar f ≤ unifMean f := by
  refine (unifVar_le_mean_sq f).trans ?_
  unfold unifMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro X _
  nlinarith [hf X]
end ZamirInversion581.Mult.F24
end


