-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramEntries.Block5.entryEval11_4_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-08T17:47:46.148515+00:00
-- url     : https://prove2.me/submissions/1c3804f2-01d8-4507-a0e2-6627a5b8d0d4

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_6e.hex_b4.Def_OAIQ106E041
import Definitions.hex_ce.hex_8b.Def_OAIQ106E044
import Definitions.hex_8d.hex_ed.Def_OAIQ106E050
import Definitions.hex_39.hex_08.Def_OAIQ106E151
import Definitions.hex_51.hex_eb.Def_OAIQ106E153
import Definitions.hex_e2.hex_5a.Def_OAIQ106E170
import Definitions.hex_c4.hex_f3.Def_OAIQ106E172

section
-- module Solutions.OAIQ106_MUB.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mathematical definitions for the exact Fourier companion.

The character normalization is exactly 1/6, not an unnormalized sum.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem unit_ne_zero {z : ℂ} (hz : Complex.normSq z = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

theorem character_add (x : Coord → ℂ) (hx : ∀ i, x i ≠ 0) (a b : Charge) :
    character x (a + b) = character x a * character x b := by
  simp only [character, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Fourier_Characters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem unit_inv_eq_conj {z : ℂ} (hz : Complex.normSq z = 1) : z⁻¹ = conj z := by
  simp [Complex.inv_def, hz]

theorem character_neg (x : Coord → ℂ) (hx : ∀ i, Complex.normSq (x i) = 1)
    (a : Charge) : character x (-a) = conj (character x a) := by
  simp only [character, Pi.neg_apply, zpow_neg, map_prod, map_zpow₀]
  apply Finset.prod_congr rfl
  intro i _
  rw [← unit_inv_eq_conj (hx i), inv_zpow]

theorem g_neg {H : CMatrix} (hH : IsHadamard H) (a : Charge) :
    g H (-a) = conj (g H a) := by
  simp only [g, character_neg _ (fun i => hH.1 i _) a, map_mul, map_sum,
    map_inv₀, map_ofNat]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Bases_Transitions
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem sqrt_six_square : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
  have h : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

theorem sqrt_six_normSq : Complex.normSq (Real.sqrt 6 : ℂ) = 6 := by
  rw [Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

theorem transition_column_inner (b c d : Basis) (k l : Coord) :
    (∑ i, conj (transition b c i k) * transition b d i l) =
      6 * inner ℂ (c k) (d l) := by
  have hterm (i : Coord) : conj (transition b c i k) * transition b d i l =
      6 * (inner ℂ (c k) (b i) * inner ℂ (b i) (d l)) := by
    simp only [transition, map_mul, Complex.conj_ofReal, inner_conj_symm]
    calc
      _ = (Real.sqrt 6 : ℂ) ^ 2 *
        (inner ℂ (c k) (b i) * inner ℂ (b i) (d l)) := by ring
      _ = _ := by rw [sqrt_six_square]
  simp_rw [hterm]
  rw [← Finset.mul_sum, b.sum_inner_mul_inner]

theorem transition_isHadamard {m : ℕ} (B : Fin m → Basis) (hB : IsMUBFamily B)
    (r s : Fin m) (hrs : r ≠ s) : IsHadamard (transition (B r) (B s)) := by
  refine ⟨?_, ?_⟩
  · intro i k
    rw [transition, map_mul, sqrt_six_normSq, hB r s hrs i k]
    norm_num
  · ext i j
    change (∑ k, conj (transition (B r) (B s) k i) * transition (B r) (B s) k j) =
      (6 : ℂ) * (if i = j then 1 else 0)
    rw [transition_column_inner, (B s).inner_eq_ite]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Bases_CompleteFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem relativeMatrix_isHadamard (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (s : Coord) : IsHadamard (relativeMatrix B r s) :=
  transition_isHadamard B hB r (r.succAbove s) (r.ne_succAbove s)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_CompareMerge
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_reindex _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Sparse collection needs only a computable comparison, not order axioms.
The comparison changes the representation but never its real evaluation. -/
namespace MUB6.Certificate.Integer.Sparse

variable {ι : Type*} [DecidableEq ι]

theorem eval_mergeByFuel (less : ι → ι → Bool) (fuel : ℕ)
    (a b : Sparse ι) (x : ι → ℝ) :
    eval (mergeByFuel less fuel a b) x = eval a x + eval b x := by
  induction fuel generalizing a b with
  | zero => simp [mergeByFuel]
  | succ fuel ih =>
    cases a with
    | nil => simp [mergeByFuel]
    | cons a as =>
      cases b with
      | nil => simp [mergeByFuel]
      | cons b bs =>
        simp only [mergeByFuel]
        split_ifs with hlt heq hz
        · simp only [eval_cons, ih]
          ring
        · simp only [ih, eval_cons]
          have hc : (a.2 : ℝ) + (b.2 : ℝ) = 0 := by exact_mod_cast hz
          have hcx := congrArg (fun z : ℝ => z * x b.1) hc
          simp only [add_mul, zero_mul] at hcx
          rw [heq]
          linarith
        · simp only [eval_cons, ih, Int.cast_add]
          rw [heq]
          ring
        · simp only [eval_cons, ih]
          ring

@[simp] theorem eval_mergeBy (less : ι → ι → Bool) (a b : Sparse ι) (x : ι → ℝ) :
    eval (mergeBy less a b) x = eval a x + eval b x := eval_mergeByFuel _ _ _ _ _

omit [DecidableEq ι] in
theorem eval_flatten (vs : List (Sparse ι)) (x : ι → ℝ) :
    eval vs.flatten x = (vs.map (fun v => eval v x)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

theorem eval_mergePairs (less : ι → ι → Bool) (vs : List (Sparse ι)) (x : ι → ℝ) :
    ((mergePairs less vs).map (fun v => eval v x)).sum =
      (vs.map (fun v => eval v x)).sum := by
  induction vs using mergePairs.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b rest ih => simp [mergePairs, ih, add_assoc]

theorem eval_collectLevels (less : ι → ι → Bool) (fuel : ℕ)
    (vs : List (Sparse ι)) (x : ι → ℝ) :
    eval (collectLevels less fuel vs) x = (vs.map (fun v => eval v x)).sum := by
  induction fuel generalizing vs with
  | zero => exact eval_flatten vs x
  | succ fuel ih =>
    cases vs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [collectLevels]
      | cons b rest =>
        rw [collectLevels, ih, eval_mergePairs]

@[simp] theorem eval_collectBalanced (less : ι → ι → Bool) (v : Sparse ι) (x : ι → ℝ) :
    eval (collectBalanced less v) x = eval v x := by
  rw [collectBalanced, eval_collectLevels]
  simp [eval, Function.comp_def]

end MUB6.Certificate.Integer.Sparse

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_Averages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace MUB6

theorem average_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : κ → ℝ) : average (f ∘ e) = average f := by
  simp only [average, Fintype.card_congr e, Function.comp_apply, e.sum_comp]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_AverageAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem average_congr {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    average f = average g := by
  congr 1
  exact funext h

theorem average_mul (c : ℝ) (f : ι → ℝ) :
    average (fun i => c * f i) = c * average f := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem average_sum (f : ι → κ → ℝ) :
    average (fun i => ∑ k, f i k) = ∑ k, average (fun i => f i k) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_prod (f : ι × κ → ℝ) :
    average f = average (fun i => average (fun k => f (i, k))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_Sampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite sampling identities. The splitting theorem below is the counting
step behind contraction of an order-one row; it is independent of the values
of the matrix entries and uses no certificate data. -/

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace MUB6.Sampling

variable {A B V : Type*} [Fintype A] [Fintype B] [AddCommMonoid V]

theorem sum_injective_extension {p : ℕ} (f : (Fin p ↪ B) → B → V) :
    (∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0)) =
      ∑ e : Fin p ↪ B, ∑ b : {b // b ∉ Set.range e}, f e b := by
  classical
  have h := (Equiv.embeddingFinSucc p B).sum_comp
    (fun x : Σ e : Fin p ↪ B, {b // b ∉ Set.range e} => f x.1 x.2)
  simpa [dropFirst, Fintype.sum_sigma] using h

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_SamplingAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MUB6.Sampling

theorem unused_card {p n : ℕ} (e : Fin p ↪ Fin n)
    [Fintype {i // i ∉ Set.range e}] :
    Fintype.card {i // i ∉ Set.range e} = n - p := by
  rw [Fintype.card_subtype_compl]
  have hr : Fintype.card {i // i ∈ Set.range e} = p := by
    rw [Fintype.card_range, Fintype.card_fin]
  rw [hr, Fintype.card_fin]

theorem embedding_succ_card (p n : ℕ) :
    Fintype.card (Fin (p + 1) ↪ Fin n) =
      Fintype.card (Fin p ↪ Fin n) * (n - p) := by
  rw [Fintype.card_congr (Equiv.embeddingFinSucc p (Fin n)), Fintype.card_sigma]
  simp only [unused_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem sum_dropFirst {p n : ℕ} (f : (Fin p ↪ Fin n) → ℝ) :
    (∑ e : Fin (p + 1) ↪ Fin n, f (dropFirst e)) =
      (n - p : ℕ) * ∑ e, f e := by
  have hs := sum_injective_extension (fun e (_ : Fin n) => f e)
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]

/-- Deleting a coordinate of a uniform injection leaves a uniform injection. -/
theorem average_dropFirst {p n : ℕ} (hp : p < n) (f : (Fin p ↪ Fin n) → ℝ) :
    average (fun e : Fin (p + 1) ↪ Fin n => f (dropFirst e)) = average f := by
  have hd : ((n - p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp)
  unfold average
  rw [embedding_succ_card, Nat.cast_mul, sum_dropFirst, mul_inv_rev]
  calc
    _ = (((n - p : ℕ) : ℝ)⁻¹ * (n - p : ℕ)) *
        ((Fintype.card (Fin p ↪ Fin n) : ℝ)⁻¹ * ∑ e, f e) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hd, one_mul]

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_EmbeddedCharge
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem embedCharge_outside {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) (i : Coord)
    (hi : i ∉ Set.range ρ) : embedCharge ρ a i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem embedCharge_neg {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    embedCharge ρ (-a) = -embedCharge ρ a := by
  funext i
  by_cases hi : i ∈ Set.range ρ
  · obtain ⟨j, rfl⟩ := hi
    simp
  · simp [Pi.neg_apply, embedCharge_outside ρ _ i hi]

theorem character_embedCharge {p : ℕ} (x : Coord → ℂ) (ρ : Fin p ↪ Coord)
    (a : Fin p → ℤ) : character x (embedCharge ρ a) = ∏ i, x (ρ i) ^ a i := by
  symm
  apply Fintype.prod_of_injective ρ ρ.injective (fun i => x (ρ i) ^ a i)
    (fun i => x i ^ embedCharge ρ a i)
  · intro i hi
    rw [embedCharge_outside ρ a i hi, zpow_zero]
  · intro i
    rw [embedCharge_apply]

theorem rowFourier_eq_g {p : ℕ} (H : CMatrix) (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier H ρ a = g H (embedCharge ρ a) := by
  simp only [rowFourier, g, character_embedCharge]

theorem rowFourier_neg {p : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier H ρ (-a) = conj (rowFourier H ρ a) := by
  rw [rowFourier_eq_g, embedCharge_neg, g_neg hH, rowFourier_eq_g]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem rowFourier_row_permutation {p : ℕ} (H : CMatrix) (a : Fin p → ℤ)
    (σ : Equiv.Perm (Fin p)) (ρ : Fin p ↪ Coord) :
    rowFourier H ρ (a ∘ σ) =
      rowFourier H (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) a := by
  unfold rowFourier
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Equiv.embeddingCongr_apply, Function.Embedding.congr_apply,
    Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun i => H (ρ (σ.symm i)) k ^ a i)

theorem mixedMoment_row_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin p)) :
    mixedMoment B (fun i j => A (σ i) j) label = mixedMoment B A label := by
  apply average_congr
  intro r
  have h (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) :
      mixedIntegrand B (fun i j => A (σ i) j) label r ρ τ =
        mixedIntegrand B A label r (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) τ := by
    apply Finset.prod_congr rfl
    intro j _
    exact rowFourier_row_permutation _ (fun i => A i j) σ ρ
  simp_rw [h]
  exact average_equiv (Equiv.embeddingCongr σ (Equiv.refl Coord))
    (fun ρ : Fin p ↪ Coord => average (fun τ : Fin l ↪ Coord =>
      (mixedIntegrand B A label r ρ τ).re))

theorem mixedMoment_label_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin l)) :
    mixedMoment B A (σ ∘ label) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  have h (τ : Fin l ↪ Coord) : mixedIntegrand B A (σ ∘ label) r ρ τ =
      mixedIntegrand B A label r ρ (Equiv.embeddingCongr σ.symm (Equiv.refl Coord) τ) := by
    rfl
  simp_rw [h]
  exact average_equiv (Equiv.embeddingCongr σ.symm (Equiv.refl Coord))
    (fun τ : Fin l ↪ Coord => (mixedIntegrand B A label r ρ τ).re)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem mixedMoment_unused_first_label {p n l : ℕ} (hl : l < 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) :
    mixedMoment B A (Fin.succ ∘ label) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  change average (fun τ : Fin (l + 1) ↪ Coord =>
    (mixedIntegrand B A label r ρ (Sampling.dropFirst τ)).re) = _
  exact Sampling.average_dropFirst hl
    (fun τ : Fin l ↪ Coord => (mixedIntegrand B A label r ρ τ).re)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedLabelEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6

/-- Injective renaming, including adding unused labels, preserves the moment. -/
theorem mixedMoment_label_embedding {p n l k : ℕ} (hk : k ≤ 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (e : Fin l ↪ Fin k) (label : Fin n → Fin l) :
    mixedMoment B A (e ∘ label) = mixedMoment B A label := by
  have hcard : l ≤ k := by
    simpa using Fintype.card_le_of_injective e e.injective
  induction k generalizing l with
  | zero =>
      have hl : l = 0 := Nat.eq_zero_of_le_zero hcard
      subst l
      have he : e ∘ label = label := funext fun j => Fin.elim0 (label j)
      rw [he]
  | succ k ih =>
      by_cases hl : l = k + 1
      · subst l
        let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective e
          ⟨e.injective, Finite.surjective_of_injective e.injective⟩
        exact mixedMoment_label_permutation B A label σ
      · have hlk : l ≤ k := by omega
        let f : Fin l ↪ Fin k := Fin.castLEEmb hlk
        obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
          (fun i => (f i).succ) e (fun _ _ h => f.injective (Fin.succ_inj.mp h)) e.injective
        have he : e ∘ label = σ ∘ (Fin.succ ∘ (f ∘ label)) := by
          funext j
          exact (hσ (label j)).symm
        rw [he, mixedMoment_label_permutation,
          mixedMoment_unused_first_label (show k < 6 by omega)]
        exact ih (by omega) f label hlk

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedShifts
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem mixedIntegrand_three {l : ℕ} (B : Fin 7 → Basis) (a b c : Charge)
    (s t u : Fin l) (r : Fin 7) (ρ : Coord ↪ Coord) (τ : Fin l ↪ Coord) :
    mixedIntegrand B (tripleCharges a b c) ![s, t, u] r ρ τ =
      g (sampledMatrix B r ρ (τ s)) a * g (sampledMatrix B r ρ (τ t)) b *
        g (sampledMatrix B r ρ (τ u)) c := by
  simp [mixedIntegrand, tripleCharges, Fin.prod_univ_succ, rowFourier, g, character,
    sampledMatrix, mul_assoc]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_AuxiliaryGram
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Auxiliary-column Gram matrices

The functions in manuscript §4 are interpreted, with the same sampled
column in all factors. Real Gram forms are nonnegative for any real positive
semidefinite coefficient matrix. No numerical certificate is assumed here.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix

namespace MUB6

section RealGram
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

lemma realGram_sum_left (F : ι → Ω → ℂ) (G : Ω → ℂ) :
    realGram (fun ω => ∑ i, F i ω) G = ∑ i, realGram (F i) G := by
  simp only [realGram, Finset.sum_mul, Complex.re_sum, average_sum]

lemma realGram_sum_right (F : Ω → ℂ) (G : ι → Ω → ℂ) :
    realGram F (fun ω => ∑ i, G i ω) = ∑ i, realGram F (G i) := by
  simp only [realGram, map_sum, Finset.mul_sum, Complex.re_sum, average_sum]

lemma realGram_smul_left (c : ℝ) (F G : Ω → ℂ) :
    realGram (fun ω => (c : ℂ) * F ω) G = c * realGram F G := by
  simp only [realGram, mul_assoc, Complex.re_ofReal_mul, average_mul]

lemma realGram_smul_right (c : ℝ) (F G : Ω → ℂ) :
    realGram F (fun ω => (c : ℂ) * G ω) = c * realGram F G := by
  simp only [realGram, map_mul, Complex.conj_ofReal]
  simp_rw [mul_left_comm (F _) (c : ℂ), Complex.re_ofReal_mul]
  exact average_mul c _

lemma realGram_symm (F G : Ω → ℂ) : realGram F G = realGram G F := by
  apply average_congr
  intro ω
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end RealGram

lemma average_column_re (f : Coord → ℂ) :
    average (fun k => (f k).re) = ((6 : ℂ)⁻¹ * ∑ k, f k).re := by
  norm_num [average, Complex.mul_re, Complex.re_sum]

lemma auxiliaryCharacter_product (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (a v : Charge) (ω : AuxiliarySample) :
    auxiliaryCharacter B (-a) ω * conj (auxiliaryCharacter B (-v) ω) =
      auxiliaryCharacter B (v - a) ω := by
  let x : Coord → ℂ := fun i => relativeMatrix B ω.1 (ω.2.2.1 0) (ω.2.1 i) ω.2.2.2
  have hx (i : Coord) : Complex.normSq (x i) = 1 :=
    (relativeMatrix_isHadamard B hB ω.1 _).1 _ _
  change character x (-a) * conj (character x (-v)) = character x (v - a)
  rw [character_neg x hx v, Complex.conj_conj, sub_eq_add_neg,
    character_add x (fun i => unit_ne_zero (hx i))]
  ring

lemma elementaryAuxiliary_product (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Coord) (a v : Charge) (ω : AuxiliarySample) :
    elementaryAuxiliary B s a ω * conj (elementaryAuxiliary B t v ω) =
      rowFourier (relativeMatrix B ω.1 (ω.2.2.1 s)) ω.2.1 a *
      rowFourier (relativeMatrix B ω.1 (ω.2.2.1 t)) ω.2.1 (-v) *
      auxiliaryCharacter B (v - a) ω := by
  simp only [elementaryAuxiliary, map_mul]
  rw [← rowFourier_neg (relativeMatrix_isHadamard B hB ω.1 _) ω.2.1 v]
  have h := auxiliaryCharacter_product B hB a v ω
  calc
    _ = (rowFourier (relativeMatrix B ω.1 (ω.2.2.1 s)) ω.2.1 a *
        rowFourier (relativeMatrix B ω.1 (ω.2.2.1 t)) ω.2.1 (-v)) *
        (auxiliaryCharacter B (-a) ω * conj (auxiliaryCharacter B (-v) ω)) := by ring
    _ = _ := by rw [h]

lemma elementaryAuxiliary_column_average (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Coord) (a v : Charge) (r : Fin 7) (ρ τ : Coord ↪ Coord) :
    average (fun k => (elementaryAuxiliary B s a (r, ρ, τ, k) *
      conj (elementaryAuxiliary B t v (r, ρ, τ, k))).re) =
      (rowFourier (relativeMatrix B r (τ s)) ρ a *
        rowFourier (relativeMatrix B r (τ t)) ρ (-v) *
        rowFourier (relativeMatrix B r (τ 0)) ρ (v - a)).re := by
  simp_rw [elementaryAuxiliary_product B hB]
  rw [average_column_re]
  simp only [auxiliaryCharacter, rowFourier, character]
  rw [← Finset.mul_sum]
  congr 1
  ring

/-- Integrating out the common column gives a three-factor mixed moment. -/
theorem elementaryAuxiliary_gram (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Coord) (a v : Charge) :
    realGram (elementaryAuxiliary B s a) (elementaryAuxiliary B t v) =
      mixedMoment B (gramCharges a v) (gramLabels s t) := by
  simp only [realGram, average_prod]
  unfold mixedMoment
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  apply average_congr
  intro τ
  rw [elementaryAuxiliary_column_average B hB]
  change _ = (mixedIntegrand B (tripleCharges a (-v) (v - a)) ![s, t, 0] r ρ τ).re
  rw [mixedIntegrand_three]
  rfl

private lemma pair_labels_relabel (B : Fin 7 → Basis) (a v : Charge)
    (q : Fin 3 → Fin 2) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (pairLabelEmbedding s ∘ q) =
      mixedMoment B (gramCharges a v) (pairLabelEmbedding 0 ∘ q) :=
  (mixedMoment_label_embedding (by decide) B _ (pairLabelEmbedding s) q).trans
    (mixedMoment_label_embedding (by decide) B _ (pairLabelEmbedding 0) q).symm

lemma gramMoment_zero_succ (B : Fin 7 → Basis) (a v : Charge) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (gramLabels 0 s.succ) =
      mixedMoment B (gramCharges a v) (gramLabels 0 1) := by
  have h := pair_labels_relabel B a v ![1, 0, 1] s
  have hs : pairLabelEmbedding s ∘ ![1, 0, 1] = gramLabels 0 s.succ := by
    funext j
    fin_cases j <;> rfl
  have h0 : pairLabelEmbedding 0 ∘ ![1, 0, 1] = gramLabels 0 1 := by
    funext j
    fin_cases j <;> rfl
  rwa [hs, h0] at h

lemma gramMoment_succ_zero (B : Fin 7 → Basis) (a v : Charge) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (gramLabels s.succ 0) =
      mixedMoment B (gramCharges a v) (gramLabels 1 0) := by
  have h := pair_labels_relabel B a v ![0, 1, 1] s
  have hs : pairLabelEmbedding s ∘ ![0, 1, 1] = gramLabels s.succ 0 := by
    funext j
    fin_cases j <;> rfl
  have h0 : pairLabelEmbedding 0 ∘ ![0, 1, 1] = gramLabels 1 0 := by
    funext j
    fin_cases j <;> rfl
  rwa [hs, h0] at h

lemma gramMoment_succ_self (B : Fin 7 → Basis) (a v : Charge) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (gramLabels s.succ s.succ) =
      mixedMoment B (gramCharges a v) (gramLabels 1 1) := by
  have h := pair_labels_relabel B a v ![0, 0, 1] s
  have hs : pairLabelEmbedding s ∘ ![0, 0, 1] = gramLabels s.succ s.succ := by
    funext j
    fin_cases j <;> rfl
  have h0 : pairLabelEmbedding 0 ∘ ![0, 0, 1] = gramLabels 1 1 := by
    funext j
    fin_cases j <;> rfl
  rwa [hs, h0] at h

lemma gramMoment_succ_distinct (B : Fin 7 → Basis) (a v : Charge) (s t : Fin 5)
    (hst : s ≠ t) :
    mixedMoment B (gramCharges a v) (gramLabels s.succ t.succ) =
      mixedMoment B (gramCharges a v) (gramLabels 1 2) := by
  have h := mixedMoment_label_embedding (by decide) B (gramCharges a v)
    (tripleLabelEmbedding s t hst) id
  have h0 := mixedMoment_label_embedding (by decide) B (gramCharges a v)
    (tripleLabelEmbedding 0 1 (by decide)) id
  exact h.trans h0.symm

lemma auxiliaryF_zero (B : Fin 7 → Basis) (a : Charge) :
    auxiliaryF B 0 a = elementaryAuxiliary B 0 a := by simp [auxiliaryF]

lemma auxiliaryF_one (B : Fin 7 → Basis) (a : Charge) :
    auxiliaryF B 1 a = fun ω => (((5 : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ s : Fin 5, elementaryAuxiliary B s.succ a ω := by
  simp [auxiliaryF]

/-- The `(0,0)` case of the manuscript Gram formula. -/
theorem auxiliaryGram_zero_zero (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 0 a) (auxiliaryF B 0 v) =
      mixedMoment B (gramCharges a v) (gramLabels 0 0) := by
  rw [auxiliaryF_zero, auxiliaryF_zero, elementaryAuxiliary_gram B hB]

/-- The `(0,1)` case of the manuscript Gram formula. -/
theorem auxiliaryGram_zero_one (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 0 a) (auxiliaryF B 1 v) =
      mixedMoment B (gramCharges a v) (gramLabels 0 1) := by
  rw [auxiliaryF_zero, auxiliaryF_one, realGram_smul_right, realGram_sum_right]
  simp_rw [elementaryAuxiliary_gram B hB, gramMoment_zero_succ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The `(1,0)` case of the manuscript Gram formula. -/
theorem auxiliaryGram_one_zero (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 1 a) (auxiliaryF B 0 v) =
      mixedMoment B (gramCharges a v) (gramLabels 1 0) := by
  rw [auxiliaryF_one, auxiliaryF_zero, realGram_smul_left, realGram_sum_left]
  simp_rw [elementaryAuxiliary_gram B hB, gramMoment_succ_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma five_by_five_same_different (A C : ℝ) :
    (∑ s : Fin 5, ∑ t : Fin 5, if s = t then A else C) = 5 * A + 20 * C := by
  have h (s t : Fin 5) : (if s = t then A else C) = (if s = t then A - C else 0) + C := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp
  ring

/-- Five diagonal and twenty off-diagonal choices produce the exact `1/5`
and `4/5` coefficients in the `(1,1)` Gram entry. -/
theorem auxiliaryGram_one_one (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 1 a) (auxiliaryF B 1 v) =
      (1 / 5 : ℝ) * mixedMoment B (gramCharges a v) (gramLabels 1 1) +
      (4 / 5 : ℝ) * mixedMoment B (gramCharges a v) (gramLabels 1 2) := by
  rw [auxiliaryF_one, auxiliaryF_one, realGram_smul_left, realGram_smul_right,
    realGram_sum_left]
  simp_rw [realGram_sum_right, elementaryAuxiliary_gram B hB]
  have h (s t : Fin 5) : mixedMoment B (gramCharges a v) (gramLabels s.succ t.succ) =
      if s = t then mixedMoment B (gramCharges a v) (gramLabels 1 1)
      else mixedMoment B (gramCharges a v) (gramLabels 1 2) := by
    by_cases hst : s = t
    · subst t
      rw [ite_eq_left rfl]
      exact gramMoment_succ_self B a v s
    · rw [ite_eq_right hst]
      exact gramMoment_succ_distinct B a v s t hst
  simp_rw [h]
  rw [five_by_five_same_different]
  ring

/-- A uniform statement of all three entries other than `(1,1)`. -/
theorem auxiliaryGram_other (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (hst : ¬ (s = 1 ∧ t = 1)) (a v : Charge) :
    realGram (auxiliaryF B s a) (auxiliaryF B t v) =
      mixedMoment B (gramCharges a v)
        (gramLabels (Fin.castLE (by decide : 2 ≤ 6) s) (Fin.castLE (by decide : 2 ≤ 6) t)) := by
  fin_cases s <;> fin_cases t
  · exact auxiliaryGram_zero_zero B hB a v
  · exact auxiliaryGram_zero_one B hB a v
  · exact auxiliaryGram_one_zero B hB a v
  · exact (hst ⟨rfl, rfl⟩).elim

theorem auxiliaryGram_eq (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (a v : Charge) :
    realGram (auxiliaryF B s a) (auxiliaryF B t v) =
      auxiliaryMixedEntry B s t a v := by
  unfold auxiliaryMixedEntry
  split_ifs with hst
  · rcases hst with ⟨rfl, rfl⟩
    exact auxiliaryGram_one_one B hB a v
  · exact auxiliaryGram_other B hB s t hst a v

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_GramNormalization
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Row permutation and symmetry normalization of auxiliary Gram terms.
The normalizer is executable, but its interpretation theorem is an ordinary
proof valid for arbitrary complex mutually unbiased bases. -/

open scoped BigOperators

namespace MUB6.GramNormalization

theorem orderedKey_leftCharge (s t : Fin 2) (a v : Charge) :
    (orderedKey s t a v).leftCharge = a ∘ rowPermutation a v := by
  funext i
  have hi : i.val < (rowOrder a v).length := by rw [rowOrder_length]; exact i.isLt
  simp [Key.leftCharge, orderedKey, List.getD_eq_getElem?_getD, hi,
    rowPermutation, Equiv.ofBijective, rowAt]

theorem orderedKey_rightCharge (s t : Fin 2) (a v : Charge) :
    (orderedKey s t a v).rightCharge = v ∘ rowPermutation a v := by
  funext i
  have hi : i.val < (rowOrder a v).length := by rw [rowOrder_length]; exact i.isLt
  simp [Key.rightCharge, orderedKey, List.getD_eq_getElem?_getD, hi,
    rowPermutation, Equiv.ofBijective, rowAt]

theorem auxiliaryMixedEntry_row_permutation (B : Fin 7 → Basis)
    (s t : Fin 2) (a v : Charge) (π : Equiv.Perm Coord) :
    auxiliaryMixedEntry B s t (a ∘ π) (v ∘ π) = auxiliaryMixedEntry B s t a v := by
  have h : gramCharges (a ∘ π) (v ∘ π) = fun i j => gramCharges a v (π i) j := rfl
  simp only [auxiliaryMixedEntry, h, mixedMoment_row_permutation]

theorem auxiliaryMixedEntry_symm (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (a v : Charge) :
    auxiliaryMixedEntry B s t a v = auxiliaryMixedEntry B t s v a := by
  rw [← auxiliaryGram_eq B hB, ← auxiliaryGram_eq B hB, realGram_symm]

theorem eval_orderedKey (B : Fin 7 → Basis) (s t : Fin 2) (a v : Charge) :
    eval B (orderedKey s t a v) = auxiliaryMixedEntry B s t a v := by
  unfold eval
  rw [orderedKey_leftCharge, orderedKey_rightCharge]
  exact auxiliaryMixedEntry_row_permutation B s t a v (rowPermutation a v)

theorem eval_normalize (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (a v : Charge) :
    eval B (normalize s t a v) = auxiliaryMixedEntry B s t a v := by
  unfold normalize
  split <;> rw [eval_orderedKey]
  exact auxiliaryMixedEntry_symm B hB t s v a

end MUB6.GramNormalization

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_GramPolynomial
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_reindex _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite auxiliary Gram products interpreted as sparse normalized keys. -/
namespace MUB6.Certificate.GramPolynomial

open GramFunctions GramNormalization
open scoped BigOperators

theorem normalizedRow_eval (s : Fin 2) (a : Charge) (Q : LinearForm)
    (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (normalizedRow s a Q) (GramNormalization.eval B) =
      ∑ j, ((Q.terms j).coefficient : ℝ) *
        auxiliaryMixedEntry B s (Q.terms j).tag a (Q.terms j).charge := by
  simp [normalizedRow, Integer.Sparse.eval, List.map_ofFn, List.sum_ofFn,
    GramNormalization.eval_normalize B hB]

theorem mixedGram_eq_rows (P Q : LinearForm) (B : Fin 7 → Basis)
    (hB : IsMUBFamily B) :
    P.mixedGram Q B = ∑ i, ((P.terms i).coefficient : ℝ) *
      Integer.Sparse.eval (normalizedRow (P.terms i).tag (P.terms i).charge Q)
        (GramNormalization.eval B) := by
  simp_rw [normalizedRow_eval _ _ _ B hB, Finset.mul_sum]
  unfold LinearForm.mixedGram
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem collectWeightedRows_eval {n : ℕ} (rows : Fin n → Integer.Sparse Key)
    (weights : Fin n → ℤ) (x : Key → ℝ) :
    Integer.Sparse.eval
      (Integer.Sparse.collectLevels keyLess n
        (List.ofFn fun i => Integer.Sparse.scale (weights i) (rows i))) x =
      ∑ i, (weights i : ℝ) * Integer.Sparse.eval (rows i) x := by
  rw [Integer.Sparse.eval_collectLevels]
  simp [List.map_ofFn, List.sum_ofFn]

end MUB6.Certificate.GramPolynomial

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramRows_Block179
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramRows

open GramNormalization

theorem rawRowCheck19844 : GramPolynomial.normalizedRow 0 ![1, -2, -1, 0, 0, 2] GramFunctions.Block5.form4 = rawRow19844 := by decide +kernel

theorem rowCheck19844 : row19844 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19844 := by decide +kernel

theorem rowEval19844 (x : Key → ℝ) : Integer.Sparse.eval row19844 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, -1, 0, 0, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19844, Integer.Sparse.eval_collectBalanced, rawRowCheck19844]

theorem rawRowCheck19845 : GramPolynomial.normalizedRow 0 ![1, -2, -1, 0, 2, 0] GramFunctions.Block5.form4 = rawRow19845 := by decide +kernel

theorem rowCheck19845 : row19845 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19845 := by decide +kernel

theorem rowEval19845 (x : Key → ℝ) : Integer.Sparse.eval row19845 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, -1, 0, 2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19845, Integer.Sparse.eval_collectBalanced, rawRowCheck19845]

theorem rawRowCheck19846 : GramPolynomial.normalizedRow 0 ![1, -2, -1, 2, 0, 0] GramFunctions.Block5.form4 = rawRow19846 := by decide +kernel

theorem rowCheck19846 : row19846 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19846 := by decide +kernel

theorem rowEval19846 (x : Key → ℝ) : Integer.Sparse.eval row19846 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, -1, 2, 0, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19846, Integer.Sparse.eval_collectBalanced, rawRowCheck19846]

theorem rawRowCheck19847 : GramPolynomial.normalizedRow 0 ![1, -2, 0, -1, 0, 2] GramFunctions.Block5.form4 = rawRow19847 := by decide +kernel

theorem rowCheck19847 : row19847 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19847 := by decide +kernel

theorem rowEval19847 (x : Key → ℝ) : Integer.Sparse.eval row19847 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 0, -1, 0, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19847, Integer.Sparse.eval_collectBalanced, rawRowCheck19847]

theorem rawRowCheck19848 : GramPolynomial.normalizedRow 0 ![1, -2, 0, -1, 2, 0] GramFunctions.Block5.form4 = rawRow19848 := by decide +kernel

theorem rowCheck19848 : row19848 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19848 := by decide +kernel

theorem rowEval19848 (x : Key → ℝ) : Integer.Sparse.eval row19848 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 0, -1, 2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19848, Integer.Sparse.eval_collectBalanced, rawRowCheck19848]

theorem rawRowCheck19849 : GramPolynomial.normalizedRow 0 ![1, -2, 0, 0, -1, 2] GramFunctions.Block5.form4 = rawRow19849 := by decide +kernel

theorem rowCheck19849 : row19849 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19849 := by decide +kernel

theorem rowEval19849 (x : Key → ℝ) : Integer.Sparse.eval row19849 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 0, 0, -1, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19849, Integer.Sparse.eval_collectBalanced, rawRowCheck19849]

theorem rawRowCheck19850 : GramPolynomial.normalizedRow 0 ![1, -2, 0, 0, 2, -1] GramFunctions.Block5.form4 = rawRow19850 := by decide +kernel

theorem rowCheck19850 : row19850 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19850 := by decide +kernel

theorem rowEval19850 (x : Key → ℝ) : Integer.Sparse.eval row19850 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 0, 0, 2, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19850, Integer.Sparse.eval_collectBalanced, rawRowCheck19850]

theorem rawRowCheck19851 : GramPolynomial.normalizedRow 0 ![1, -2, 0, 2, -1, 0] GramFunctions.Block5.form4 = rawRow19851 := by decide +kernel

theorem rowCheck19851 : row19851 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19851 := by decide +kernel

theorem rowEval19851 (x : Key → ℝ) : Integer.Sparse.eval row19851 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 0, 2, -1, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19851, Integer.Sparse.eval_collectBalanced, rawRowCheck19851]

theorem rawRowCheck19852 : GramPolynomial.normalizedRow 0 ![1, -2, 0, 2, 0, -1] GramFunctions.Block5.form4 = rawRow19852 := by decide +kernel

theorem rowCheck19852 : row19852 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19852 := by decide +kernel

theorem rowEval19852 (x : Key → ℝ) : Integer.Sparse.eval row19852 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 0, 2, 0, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19852, Integer.Sparse.eval_collectBalanced, rawRowCheck19852]

theorem rawRowCheck19853 : GramPolynomial.normalizedRow 0 ![1, -2, 2, -1, 0, 0] GramFunctions.Block5.form4 = rawRow19853 := by decide +kernel

theorem rowCheck19853 : row19853 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19853 := by decide +kernel

theorem rowEval19853 (x : Key → ℝ) : Integer.Sparse.eval row19853 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 2, -1, 0, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19853, Integer.Sparse.eval_collectBalanced, rawRowCheck19853]

theorem rawRowCheck19854 : GramPolynomial.normalizedRow 0 ![1, -2, 2, 0, -1, 0] GramFunctions.Block5.form4 = rawRow19854 := by decide +kernel

theorem rowCheck19854 : row19854 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19854 := by decide +kernel

theorem rowEval19854 (x : Key → ℝ) : Integer.Sparse.eval row19854 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 2, 0, -1, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19854, Integer.Sparse.eval_collectBalanced, rawRowCheck19854]

theorem rawRowCheck19855 : GramPolynomial.normalizedRow 0 ![1, -2, 2, 0, 0, -1] GramFunctions.Block5.form4 = rawRow19855 := by decide +kernel

theorem rowCheck19855 : row19855 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19855 := by decide +kernel

theorem rowEval19855 (x : Key → ℝ) : Integer.Sparse.eval row19855 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -2, 2, 0, 0, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19855, Integer.Sparse.eval_collectBalanced, rawRowCheck19855]

theorem rawRowCheck19856 : GramPolynomial.normalizedRow 0 ![1, -1, -2, 0, 0, 2] GramFunctions.Block5.form4 = rawRow19856 := by decide +kernel

theorem rowCheck19856 : row19856 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19856 := by decide +kernel

theorem rowEval19856 (x : Key → ℝ) : Integer.Sparse.eval row19856 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, -2, 0, 0, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19856, Integer.Sparse.eval_collectBalanced, rawRowCheck19856]

theorem rawRowCheck19857 : GramPolynomial.normalizedRow 0 ![1, -1, -2, 0, 2, 0] GramFunctions.Block5.form4 = rawRow19857 := by decide +kernel

theorem rowCheck19857 : row19857 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19857 := by decide +kernel

theorem rowEval19857 (x : Key → ℝ) : Integer.Sparse.eval row19857 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, -2, 0, 2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19857, Integer.Sparse.eval_collectBalanced, rawRowCheck19857]

theorem rawRowCheck19858 : GramPolynomial.normalizedRow 0 ![1, -1, -2, 2, 0, 0] GramFunctions.Block5.form4 = rawRow19858 := by decide +kernel

theorem rowCheck19858 : row19858 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19858 := by decide +kernel

theorem rowEval19858 (x : Key → ℝ) : Integer.Sparse.eval row19858 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, -2, 2, 0, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19858, Integer.Sparse.eval_collectBalanced, rawRowCheck19858]

theorem rawRowCheck19859 : GramPolynomial.normalizedRow 0 ![1, -1, 0, -2, 0, 2] GramFunctions.Block5.form4 = rawRow19859 := by decide +kernel

theorem rowCheck19859 : row19859 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19859 := by decide +kernel

theorem rowEval19859 (x : Key → ℝ) : Integer.Sparse.eval row19859 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 0, -2, 0, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19859, Integer.Sparse.eval_collectBalanced, rawRowCheck19859]

theorem rawRowCheck19860 : GramPolynomial.normalizedRow 0 ![1, -1, 0, -2, 2, 0] GramFunctions.Block5.form4 = rawRow19860 := by decide +kernel

theorem rowCheck19860 : row19860 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19860 := by decide +kernel

theorem rowEval19860 (x : Key → ℝ) : Integer.Sparse.eval row19860 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 0, -2, 2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19860, Integer.Sparse.eval_collectBalanced, rawRowCheck19860]

theorem rawRowCheck19861 : GramPolynomial.normalizedRow 0 ![1, -1, 0, 0, -2, 2] GramFunctions.Block5.form4 = rawRow19861 := by decide +kernel

theorem rowCheck19861 : row19861 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19861 := by decide +kernel

theorem rowEval19861 (x : Key → ℝ) : Integer.Sparse.eval row19861 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 0, 0, -2, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19861, Integer.Sparse.eval_collectBalanced, rawRowCheck19861]

theorem rawRowCheck19862 : GramPolynomial.normalizedRow 0 ![1, -1, 0, 0, 2, -2] GramFunctions.Block5.form4 = rawRow19862 := by decide +kernel

theorem rowCheck19862 : row19862 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19862 := by decide +kernel

theorem rowEval19862 (x : Key → ℝ) : Integer.Sparse.eval row19862 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 0, 0, 2, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19862, Integer.Sparse.eval_collectBalanced, rawRowCheck19862]

theorem rawRowCheck19863 : GramPolynomial.normalizedRow 0 ![1, -1, 0, 2, -2, 0] GramFunctions.Block5.form4 = rawRow19863 := by decide +kernel

theorem rowCheck19863 : row19863 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19863 := by decide +kernel

theorem rowEval19863 (x : Key → ℝ) : Integer.Sparse.eval row19863 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 0, 2, -2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19863, Integer.Sparse.eval_collectBalanced, rawRowCheck19863]

theorem rawRowCheck19864 : GramPolynomial.normalizedRow 0 ![1, -1, 0, 2, 0, -2] GramFunctions.Block5.form4 = rawRow19864 := by decide +kernel

theorem rowCheck19864 : row19864 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19864 := by decide +kernel

theorem rowEval19864 (x : Key → ℝ) : Integer.Sparse.eval row19864 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 0, 2, 0, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19864, Integer.Sparse.eval_collectBalanced, rawRowCheck19864]

theorem rawRowCheck19865 : GramPolynomial.normalizedRow 0 ![1, -1, 2, -2, 0, 0] GramFunctions.Block5.form4 = rawRow19865 := by decide +kernel

theorem rowCheck19865 : row19865 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19865 := by decide +kernel

theorem rowEval19865 (x : Key → ℝ) : Integer.Sparse.eval row19865 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 2, -2, 0, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19865, Integer.Sparse.eval_collectBalanced, rawRowCheck19865]

theorem rawRowCheck19866 : GramPolynomial.normalizedRow 0 ![1, -1, 2, 0, -2, 0] GramFunctions.Block5.form4 = rawRow19866 := by decide +kernel

theorem rowCheck19866 : row19866 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19866 := by decide +kernel

theorem rowEval19866 (x : Key → ℝ) : Integer.Sparse.eval row19866 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 2, 0, -2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19866, Integer.Sparse.eval_collectBalanced, rawRowCheck19866]

theorem rawRowCheck19867 : GramPolynomial.normalizedRow 0 ![1, -1, 2, 0, 0, -2] GramFunctions.Block5.form4 = rawRow19867 := by decide +kernel

theorem rowCheck19867 : row19867 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19867 := by decide +kernel

theorem rowEval19867 (x : Key → ℝ) : Integer.Sparse.eval row19867 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, -1, 2, 0, 0, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19867, Integer.Sparse.eval_collectBalanced, rawRowCheck19867]

theorem rawRowCheck19868 : GramPolynomial.normalizedRow 0 ![1, 0, -2, -1, 0, 2] GramFunctions.Block5.form4 = rawRow19868 := by decide +kernel

theorem rowCheck19868 : row19868 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19868 := by decide +kernel

theorem rowEval19868 (x : Key → ℝ) : Integer.Sparse.eval row19868 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -2, -1, 0, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19868, Integer.Sparse.eval_collectBalanced, rawRowCheck19868]

theorem rawRowCheck19869 : GramPolynomial.normalizedRow 0 ![1, 0, -2, -1, 2, 0] GramFunctions.Block5.form4 = rawRow19869 := by decide +kernel

theorem rowCheck19869 : row19869 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19869 := by decide +kernel

theorem rowEval19869 (x : Key → ℝ) : Integer.Sparse.eval row19869 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -2, -1, 2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19869, Integer.Sparse.eval_collectBalanced, rawRowCheck19869]

theorem rawRowCheck19870 : GramPolynomial.normalizedRow 0 ![1, 0, -2, 0, -1, 2] GramFunctions.Block5.form4 = rawRow19870 := by decide +kernel

theorem rowCheck19870 : row19870 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19870 := by decide +kernel

theorem rowEval19870 (x : Key → ℝ) : Integer.Sparse.eval row19870 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -2, 0, -1, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19870, Integer.Sparse.eval_collectBalanced, rawRowCheck19870]

theorem rawRowCheck19871 : GramPolynomial.normalizedRow 0 ![1, 0, -2, 0, 2, -1] GramFunctions.Block5.form4 = rawRow19871 := by decide +kernel

theorem rowCheck19871 : row19871 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19871 := by decide +kernel

theorem rowEval19871 (x : Key → ℝ) : Integer.Sparse.eval row19871 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -2, 0, 2, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19871, Integer.Sparse.eval_collectBalanced, rawRowCheck19871]

theorem rawRowCheck19872 : GramPolynomial.normalizedRow 0 ![1, 0, -2, 2, -1, 0] GramFunctions.Block5.form4 = rawRow19872 := by decide +kernel

theorem rowCheck19872 : row19872 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19872 := by decide +kernel

theorem rowEval19872 (x : Key → ℝ) : Integer.Sparse.eval row19872 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -2, 2, -1, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19872, Integer.Sparse.eval_collectBalanced, rawRowCheck19872]

theorem rawRowCheck19873 : GramPolynomial.normalizedRow 0 ![1, 0, -2, 2, 0, -1] GramFunctions.Block5.form4 = rawRow19873 := by decide +kernel

theorem rowCheck19873 : row19873 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19873 := by decide +kernel

theorem rowEval19873 (x : Key → ℝ) : Integer.Sparse.eval row19873 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -2, 2, 0, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19873, Integer.Sparse.eval_collectBalanced, rawRowCheck19873]

theorem rawRowCheck19874 : GramPolynomial.normalizedRow 0 ![1, 0, -1, -2, 0, 2] GramFunctions.Block5.form4 = rawRow19874 := by decide +kernel

theorem rowCheck19874 : row19874 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19874 := by decide +kernel

theorem rowEval19874 (x : Key → ℝ) : Integer.Sparse.eval row19874 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -1, -2, 0, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19874, Integer.Sparse.eval_collectBalanced, rawRowCheck19874]

theorem rawRowCheck19875 : GramPolynomial.normalizedRow 0 ![1, 0, -1, -2, 2, 0] GramFunctions.Block5.form4 = rawRow19875 := by decide +kernel

theorem rowCheck19875 : row19875 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19875 := by decide +kernel

theorem rowEval19875 (x : Key → ℝ) : Integer.Sparse.eval row19875 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -1, -2, 2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19875, Integer.Sparse.eval_collectBalanced, rawRowCheck19875]

theorem rawRowCheck19876 : GramPolynomial.normalizedRow 0 ![1, 0, -1, 0, -2, 2] GramFunctions.Block5.form4 = rawRow19876 := by decide +kernel

theorem rowCheck19876 : row19876 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19876 := by decide +kernel

theorem rowEval19876 (x : Key → ℝ) : Integer.Sparse.eval row19876 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -1, 0, -2, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19876, Integer.Sparse.eval_collectBalanced, rawRowCheck19876]

theorem rawRowCheck19877 : GramPolynomial.normalizedRow 0 ![1, 0, -1, 0, 2, -2] GramFunctions.Block5.form4 = rawRow19877 := by decide +kernel

theorem rowCheck19877 : row19877 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19877 := by decide +kernel

theorem rowEval19877 (x : Key → ℝ) : Integer.Sparse.eval row19877 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -1, 0, 2, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19877, Integer.Sparse.eval_collectBalanced, rawRowCheck19877]

theorem rawRowCheck19878 : GramPolynomial.normalizedRow 0 ![1, 0, -1, 2, -2, 0] GramFunctions.Block5.form4 = rawRow19878 := by decide +kernel

theorem rowCheck19878 : row19878 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19878 := by decide +kernel

theorem rowEval19878 (x : Key → ℝ) : Integer.Sparse.eval row19878 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -1, 2, -2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19878, Integer.Sparse.eval_collectBalanced, rawRowCheck19878]

theorem rawRowCheck19879 : GramPolynomial.normalizedRow 0 ![1, 0, -1, 2, 0, -2] GramFunctions.Block5.form4 = rawRow19879 := by decide +kernel

theorem rowCheck19879 : row19879 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19879 := by decide +kernel

theorem rowEval19879 (x : Key → ℝ) : Integer.Sparse.eval row19879 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, -1, 2, 0, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19879, Integer.Sparse.eval_collectBalanced, rawRowCheck19879]

theorem rawRowCheck19880 : GramPolynomial.normalizedRow 0 ![1, 0, 0, -2, -1, 2] GramFunctions.Block5.form4 = rawRow19880 := by decide +kernel

theorem rowCheck19880 : row19880 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19880 := by decide +kernel

theorem rowEval19880 (x : Key → ℝ) : Integer.Sparse.eval row19880 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 0, -2, -1, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19880, Integer.Sparse.eval_collectBalanced, rawRowCheck19880]

theorem rawRowCheck19881 : GramPolynomial.normalizedRow 0 ![1, 0, 0, -2, 2, -1] GramFunctions.Block5.form4 = rawRow19881 := by decide +kernel

theorem rowCheck19881 : row19881 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19881 := by decide +kernel

theorem rowEval19881 (x : Key → ℝ) : Integer.Sparse.eval row19881 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 0, -2, 2, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19881, Integer.Sparse.eval_collectBalanced, rawRowCheck19881]

theorem rawRowCheck19882 : GramPolynomial.normalizedRow 0 ![1, 0, 0, -1, -2, 2] GramFunctions.Block5.form4 = rawRow19882 := by decide +kernel

theorem rowCheck19882 : row19882 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19882 := by decide +kernel

theorem rowEval19882 (x : Key → ℝ) : Integer.Sparse.eval row19882 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 0, -1, -2, 2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19882, Integer.Sparse.eval_collectBalanced, rawRowCheck19882]

theorem rawRowCheck19883 : GramPolynomial.normalizedRow 0 ![1, 0, 0, -1, 2, -2] GramFunctions.Block5.form4 = rawRow19883 := by decide +kernel

theorem rowCheck19883 : row19883 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19883 := by decide +kernel

theorem rowEval19883 (x : Key → ℝ) : Integer.Sparse.eval row19883 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 0, -1, 2, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19883, Integer.Sparse.eval_collectBalanced, rawRowCheck19883]

theorem rawRowCheck19884 : GramPolynomial.normalizedRow 0 ![1, 0, 0, 2, -2, -1] GramFunctions.Block5.form4 = rawRow19884 := by decide +kernel

theorem rowCheck19884 : row19884 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19884 := by decide +kernel

theorem rowEval19884 (x : Key → ℝ) : Integer.Sparse.eval row19884 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 0, 2, -2, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19884, Integer.Sparse.eval_collectBalanced, rawRowCheck19884]

theorem rawRowCheck19885 : GramPolynomial.normalizedRow 0 ![1, 0, 0, 2, -1, -2] GramFunctions.Block5.form4 = rawRow19885 := by decide +kernel

theorem rowCheck19885 : row19885 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19885 := by decide +kernel

theorem rowEval19885 (x : Key → ℝ) : Integer.Sparse.eval row19885 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 0, 2, -1, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19885, Integer.Sparse.eval_collectBalanced, rawRowCheck19885]

theorem rawRowCheck19886 : GramPolynomial.normalizedRow 0 ![1, 0, 2, -2, -1, 0] GramFunctions.Block5.form4 = rawRow19886 := by decide +kernel

theorem rowCheck19886 : row19886 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19886 := by decide +kernel

theorem rowEval19886 (x : Key → ℝ) : Integer.Sparse.eval row19886 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 2, -2, -1, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19886, Integer.Sparse.eval_collectBalanced, rawRowCheck19886]

theorem rawRowCheck19887 : GramPolynomial.normalizedRow 0 ![1, 0, 2, -2, 0, -1] GramFunctions.Block5.form4 = rawRow19887 := by decide +kernel

theorem rowCheck19887 : row19887 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19887 := by decide +kernel

theorem rowEval19887 (x : Key → ℝ) : Integer.Sparse.eval row19887 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 2, -2, 0, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19887, Integer.Sparse.eval_collectBalanced, rawRowCheck19887]

theorem rawRowCheck19888 : GramPolynomial.normalizedRow 0 ![1, 0, 2, -1, -2, 0] GramFunctions.Block5.form4 = rawRow19888 := by decide +kernel

theorem rowCheck19888 : row19888 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19888 := by decide +kernel

theorem rowEval19888 (x : Key → ℝ) : Integer.Sparse.eval row19888 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 2, -1, -2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19888, Integer.Sparse.eval_collectBalanced, rawRowCheck19888]

theorem rawRowCheck19889 : GramPolynomial.normalizedRow 0 ![1, 0, 2, -1, 0, -2] GramFunctions.Block5.form4 = rawRow19889 := by decide +kernel

theorem rowCheck19889 : row19889 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19889 := by decide +kernel

theorem rowEval19889 (x : Key → ℝ) : Integer.Sparse.eval row19889 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 2, -1, 0, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19889, Integer.Sparse.eval_collectBalanced, rawRowCheck19889]

theorem rawRowCheck19890 : GramPolynomial.normalizedRow 0 ![1, 0, 2, 0, -2, -1] GramFunctions.Block5.form4 = rawRow19890 := by decide +kernel

theorem rowCheck19890 : row19890 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19890 := by decide +kernel

theorem rowEval19890 (x : Key → ℝ) : Integer.Sparse.eval row19890 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 2, 0, -2, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19890, Integer.Sparse.eval_collectBalanced, rawRowCheck19890]

theorem rawRowCheck19891 : GramPolynomial.normalizedRow 0 ![1, 0, 2, 0, -1, -2] GramFunctions.Block5.form4 = rawRow19891 := by decide +kernel

theorem rowCheck19891 : row19891 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19891 := by decide +kernel

theorem rowEval19891 (x : Key → ℝ) : Integer.Sparse.eval row19891 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 0, 2, 0, -1, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19891, Integer.Sparse.eval_collectBalanced, rawRowCheck19891]

theorem rawRowCheck19892 : GramPolynomial.normalizedRow 0 ![1, 2, -2, -1, 0, 0] GramFunctions.Block5.form4 = rawRow19892 := by decide +kernel

theorem rowCheck19892 : row19892 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19892 := by decide +kernel

theorem rowEval19892 (x : Key → ℝ) : Integer.Sparse.eval row19892 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, -2, -1, 0, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19892, Integer.Sparse.eval_collectBalanced, rawRowCheck19892]

theorem rawRowCheck19893 : GramPolynomial.normalizedRow 0 ![1, 2, -2, 0, -1, 0] GramFunctions.Block5.form4 = rawRow19893 := by decide +kernel

theorem rowCheck19893 : row19893 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19893 := by decide +kernel

theorem rowEval19893 (x : Key → ℝ) : Integer.Sparse.eval row19893 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, -2, 0, -1, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19893, Integer.Sparse.eval_collectBalanced, rawRowCheck19893]

theorem rawRowCheck19894 : GramPolynomial.normalizedRow 0 ![1, 2, -2, 0, 0, -1] GramFunctions.Block5.form4 = rawRow19894 := by decide +kernel

theorem rowCheck19894 : row19894 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19894 := by decide +kernel

theorem rowEval19894 (x : Key → ℝ) : Integer.Sparse.eval row19894 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, -2, 0, 0, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19894, Integer.Sparse.eval_collectBalanced, rawRowCheck19894]

theorem rawRowCheck19895 : GramPolynomial.normalizedRow 0 ![1, 2, -1, -2, 0, 0] GramFunctions.Block5.form4 = rawRow19895 := by decide +kernel

theorem rowCheck19895 : row19895 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19895 := by decide +kernel

theorem rowEval19895 (x : Key → ℝ) : Integer.Sparse.eval row19895 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, -1, -2, 0, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19895, Integer.Sparse.eval_collectBalanced, rawRowCheck19895]

theorem rawRowCheck19896 : GramPolynomial.normalizedRow 0 ![1, 2, -1, 0, -2, 0] GramFunctions.Block5.form4 = rawRow19896 := by decide +kernel

theorem rowCheck19896 : row19896 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19896 := by decide +kernel

theorem rowEval19896 (x : Key → ℝ) : Integer.Sparse.eval row19896 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, -1, 0, -2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19896, Integer.Sparse.eval_collectBalanced, rawRowCheck19896]

theorem rawRowCheck19897 : GramPolynomial.normalizedRow 0 ![1, 2, -1, 0, 0, -2] GramFunctions.Block5.form4 = rawRow19897 := by decide +kernel

theorem rowCheck19897 : row19897 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19897 := by decide +kernel

theorem rowEval19897 (x : Key → ℝ) : Integer.Sparse.eval row19897 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, -1, 0, 0, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19897, Integer.Sparse.eval_collectBalanced, rawRowCheck19897]

theorem rawRowCheck19898 : GramPolynomial.normalizedRow 0 ![1, 2, 0, -2, -1, 0] GramFunctions.Block5.form4 = rawRow19898 := by decide +kernel

theorem rowCheck19898 : row19898 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19898 := by decide +kernel

theorem rowEval19898 (x : Key → ℝ) : Integer.Sparse.eval row19898 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, 0, -2, -1, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19898, Integer.Sparse.eval_collectBalanced, rawRowCheck19898]

theorem rawRowCheck19899 : GramPolynomial.normalizedRow 0 ![1, 2, 0, -2, 0, -1] GramFunctions.Block5.form4 = rawRow19899 := by decide +kernel

theorem rowCheck19899 : row19899 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19899 := by decide +kernel

theorem rowEval19899 (x : Key → ℝ) : Integer.Sparse.eval row19899 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, 0, -2, 0, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19899, Integer.Sparse.eval_collectBalanced, rawRowCheck19899]

theorem rawRowCheck19900 : GramPolynomial.normalizedRow 0 ![1, 2, 0, -1, -2, 0] GramFunctions.Block5.form4 = rawRow19900 := by decide +kernel

theorem rowCheck19900 : row19900 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19900 := by decide +kernel

theorem rowEval19900 (x : Key → ℝ) : Integer.Sparse.eval row19900 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, 0, -1, -2, 0] GramFunctions.Block5.form4) x := by
  rw [rowCheck19900, Integer.Sparse.eval_collectBalanced, rawRowCheck19900]

theorem rawRowCheck19901 : GramPolynomial.normalizedRow 0 ![1, 2, 0, -1, 0, -2] GramFunctions.Block5.form4 = rawRow19901 := by decide +kernel

theorem rowCheck19901 : row19901 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19901 := by decide +kernel

theorem rowEval19901 (x : Key → ℝ) : Integer.Sparse.eval row19901 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, 0, -1, 0, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19901, Integer.Sparse.eval_collectBalanced, rawRowCheck19901]

theorem rawRowCheck19902 : GramPolynomial.normalizedRow 0 ![1, 2, 0, 0, -2, -1] GramFunctions.Block5.form4 = rawRow19902 := by decide +kernel

theorem rowCheck19902 : row19902 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19902 := by decide +kernel

theorem rowEval19902 (x : Key → ℝ) : Integer.Sparse.eval row19902 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, 0, 0, -2, -1] GramFunctions.Block5.form4) x := by
  rw [rowCheck19902, Integer.Sparse.eval_collectBalanced, rawRowCheck19902]

theorem rawRowCheck19903 : GramPolynomial.normalizedRow 0 ![1, 2, 0, 0, -1, -2] GramFunctions.Block5.form4 = rawRow19903 := by decide +kernel

theorem rowCheck19903 : row19903 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow19903 := by decide +kernel

theorem rowEval19903 (x : Key → ℝ) : Integer.Sparse.eval row19903 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![1, 2, 0, 0, -1, -2] GramFunctions.Block5.form4) x := by
  rw [rowCheck19903, Integer.Sparse.eval_collectBalanced, rawRowCheck19903]

end MUB6.Certificate.GramRows

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramEntries_Block5Row11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block5

open GramRows GramNormalization GramPolynomial
open scoped BigOperators

theorem entryCheck11_4 : entry11_4 =
    Integer.Sparse.collectLevels keyLess GramFunctions.Block5.form11.size
      (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block5.form11.terms k).coefficient) (rows11_4 k)) := by decide +kernel

theorem rowsSound11_4 (k : Fin GramFunctions.Block5.form11.size) (x : Key → ℝ) :
    Integer.Sparse.eval (rows11_4 k) x =
      Integer.Sparse.eval (normalizedRow (GramFunctions.Block5.form11.terms k).tag (GramFunctions.Block5.form11.terms k).charge GramFunctions.Block5.form4) x := by
  fin_cases k
  · exact rowEval19844 x
  · exact rowEval19845 x
  · exact rowEval19846 x
  · exact rowEval19847 x
  · exact rowEval19848 x
  · exact rowEval19849 x
  · exact rowEval19850 x
  · exact rowEval19851 x
  · exact rowEval19852 x
  · exact rowEval19853 x
  · exact rowEval19854 x
  · exact rowEval19855 x
  · exact rowEval19856 x
  · exact rowEval19857 x
  · exact rowEval19858 x
  · exact rowEval19859 x
  · exact rowEval19860 x
  · exact rowEval19861 x
  · exact rowEval19862 x
  · exact rowEval19863 x
  · exact rowEval19864 x
  · exact rowEval19865 x
  · exact rowEval19866 x
  · exact rowEval19867 x
  · exact rowEval19868 x
  · exact rowEval19869 x
  · exact rowEval19870 x
  · exact rowEval19871 x
  · exact rowEval19872 x
  · exact rowEval19873 x
  · exact rowEval19874 x
  · exact rowEval19875 x
  · exact rowEval19876 x
  · exact rowEval19877 x
  · exact rowEval19878 x
  · exact rowEval19879 x
  · exact rowEval19880 x
  · exact rowEval19881 x
  · exact rowEval19882 x
  · exact rowEval19883 x
  · exact rowEval19884 x
  · exact rowEval19885 x
  · exact rowEval19886 x
  · exact rowEval19887 x
  · exact rowEval19888 x
  · exact rowEval19889 x
  · exact rowEval19890 x
  · exact rowEval19891 x
  · exact rowEval19892 x
  · exact rowEval19893 x
  · exact rowEval19894 x
  · exact rowEval19895 x
  · exact rowEval19896 x
  · exact rowEval19897 x
  · exact rowEval19898 x
  · exact rowEval19899 x
  · exact rowEval19900 x
  · exact rowEval19901 x
  · exact rowEval19902 x
  · exact rowEval19903 x

theorem entryEval11_4_e_oai (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval entry11_4 (GramNormalization.eval B) = GramFunctions.Block5.form11.mixedGram GramFunctions.Block5.form4 B := by
  rw [entryCheck11_4, collectWeightedRows_eval, mixedGram_eq_rows GramFunctions.Block5.form11 GramFunctions.Block5.form4 B hB]
  apply Finset.sum_congr rfl
  intro k _
  rw [rowsSound11_4]

end MUB6.Certificate.GramEntries.Block5

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramEntries.Block5.entryEval11_4_e_oai := @OAI.MUB6.Certificate.GramEntries.Block5.entryEval11_4_e_oai
