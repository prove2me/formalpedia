-- Prove2me | Definitions.hex_f7.hex_7f.Def_DistributedMIS_LocalLowerBound_Port1
-- name    : DistributedMIS_LocalLowerBound_Port1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:09:17.518779+00:00
-- url     : https://prove2.me/theorems/f77f948f-be17-5e1f-a7d0-cc7f4b00605b
-- title:
--   MIS LOCAL lower bound library, part 1 of 5
-- statement:
--   Part 1 of 5 of a machine-checked library proving the randomized LOCAL lower bound for maximal independent set of Seri Khoury and Aaron Schild, *No Truly Sublogarithmic-Round Algorithm for Distributed MIS in the LOCAL Model*: every randomized LOCAL algorithm that outputs an MIS with probability at least $\sigma$ needs
--
--   $$
--   T \ge \frac{\sigma}{100000}\cdot\frac{\log n}{\log\log n}
--   $$
--
--   rounds on all sufficiently large $n$.
--
--   The library is a port, to Lean 4.33 and Mathlib 0df444a, of the authors' Lean 4 development of the paper (modules `MISLocal.*`), followed by a bridge (`MISBridge.*`) to the platform's `LocalProgram` model. It covers finite probability spaces, entropy and conflict budgets, the occupancy bound, tree geometry of regular skeletons, clique blowups with random bipartite edges, tentative identifiers, the repaired simulation and the finite LOCAL obstruction. The modules in this part, in dependency order: FiniteProbability, Entropy, ConditionalEntropy, EntropyBudget, RareEntropy, Conditioning, Projection, FirstFailure, ProjectedBudget, TopLists, Extraction, ZeroRadius, IndependentEvents, FrequentLabels, ListCapture, BranchParameters, BranchTransfer, DenseMatrix, Truncation, Hellinger, EntropyProduct, ProductSources, SourceGrouping.
--
--   Each part imports the previous one. Part 5 ends with `MISBridge.main_lower_bound`, which is exactly the mission's main theorem.
--
--   **Formalization Note** The parts are published as definition units only for packaging reasons. Every unit is sorry-free and every lemma in it is fully proved.
-- source:
--   Mission source paper (LOCAL MIS lower bound), port of the authors' Lean development

import Mathlib
import Definitions.hex_07.hex_70.Def_DistributedMIS_LocalLowerBound_LocalPrograms
section
open scoped BigOperators
open scoped Classical
namespace MISLocal
noncomputable section
def bit (p : Prop) : ℝ := if p then 1 else 0
@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  classical
  by_cases h : p <;> simp [bit, h]
theorem bit_le_one (p : Prop) : bit p ≤ 1 := by
  classical
  by_cases h : p <;> simp [bit, h]
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  classical
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simp only [bit, if_neg hp]
    exact bit_nonneg q
theorem bit_not (p : Prop) : bit (¬p) = 1 - bit p := by
  classical
  by_cases h : p <;> simp [bit, h]
theorem bit_or_le (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem bit_and_lower (p q : Prop) : bit p + bit q - 1 ≤ bit (p ∧ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
structure FiniteProb (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1
namespace FiniteProb
variable {Ω : Type*} [Fintype Ω] (μ : FiniteProb Ω)
def expect (f : Ω → ℝ) : ℝ := ∑ ω, μ.weight ω * f ω
def prob (p : Ω → Prop) : ℝ := μ.expect (fun ω => bit (p ω))
theorem expect_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) :
    μ.expect f = μ.expect g := by
  simp only [expect, h]
@[simp] theorem expect_const (a : ℝ) : μ.expect (fun _ => a) = a := by
  simp [expect, ← Finset.sum_mul, μ.total]
theorem expect_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g := by
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω))
theorem expect_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.expect f := by
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (μ.nonneg ω) (h ω))
theorem expect_add (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]
theorem expect_sub (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]
theorem expect_mul (a : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => a * f ω) = a * μ.expect f := by
  simp [expect, ← Finset.mul_sum, mul_left_comm]
theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm
theorem expect_le_const {f : Ω → ℝ} {b : ℝ} (h : ∀ ω, f ω ≤ b) :
    μ.expect f ≤ b := by
  simpa using μ.expect_mono h
theorem const_le_expect {f : Ω → ℝ} {b : ℝ} (h : ∀ ω, b ≤ f ω) :
    b ≤ μ.expect f := by
  simpa using μ.expect_mono h
theorem prob_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) :
    μ.prob p = μ.prob q := by
  unfold prob
  exact μ.expect_congr (fun ω => congrArg bit (propext (h ω)))
theorem prob_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) :
    μ.prob p ≤ μ.prob q := μ.expect_mono (fun ω => bit_mono (h ω))
theorem prob_nonneg (p : Ω → Prop) : 0 ≤ μ.prob p :=
  μ.expect_nonneg (fun ω => bit_nonneg (p ω))
theorem prob_le_one (p : Ω → Prop) : μ.prob p ≤ 1 :=
  μ.expect_le_const (fun ω => bit_le_one (p ω))
@[simp] theorem prob_true : μ.prob (fun _ => True) = 1 := by simp [prob]
@[simp] theorem prob_false : μ.prob (fun _ => False) = 0 := by simp [prob]
theorem prob_not (p : Ω → Prop) : μ.prob (fun ω => ¬p ω) = 1 - μ.prob p := by
  simp only [prob, bit_not, expect_sub, expect_const]
theorem prob_or_le (p q : Ω → Prop) :
    μ.prob (fun ω => p ω ∨ q ω) ≤ μ.prob p + μ.prob q := by
  simpa only [prob, expect_add] using μ.expect_mono (fun ω => bit_or_le (p ω) (q ω))
theorem prob_and_lower (p q : Ω → Prop) :
    μ.prob p + μ.prob q - 1 ≤ μ.prob (fun ω => p ω ∧ q ω) := by
  simpa only [prob, expect_sub, expect_add, expect_const] using
    μ.expect_mono (fun ω => bit_and_lower (p ω) (q ω))
theorem prob_exists_le_sum {ι : Type*} [Fintype ι] (p : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i, p i ω) ≤ ∑ i, μ.prob (p i) := by
  classical
  unfold prob
  rw [← μ.expect_sum Finset.univ (fun i ω => bit (p i ω))]
  apply μ.expect_mono
  intro ω
  by_cases h : ∃ i, p i ω
  · obtain ⟨i, hi⟩ := h
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => bit (p j ω)) (fun j _ => bit_nonneg (p j ω)) (Finset.mem_univ i)
    simpa only [bit, if_pos hi, if_pos (show ∃ i, p i ω from ⟨i, hi⟩)] using hs
  · simp only [bit, if_neg h]
    exact Finset.sum_nonneg (fun i _ => bit_nonneg (p i ω))
def uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteProb α where
  weight _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]
theorem uniform_prob_eq_card {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) :
    (uniform α).prob p = (Fintype.card {a // p a} : ℝ) / Fintype.card α := by
  classical
  change (∑ x, (Fintype.card α : ℝ)⁻¹ * bit (p x)) = _
  rw [← Finset.mul_sum]
  simp [bit, Fintype.card_subtype, div_eq_mul_inv, mul_comm]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
theorem weight_le_one (μ : FiniteProb Ω) (ω : Ω) : μ.weight ω ≤ 1 := by
  rw [← μ.total]
  exact Finset.single_le_sum (fun i _ => μ.nonneg i) (Finset.mem_univ ω)
def pointMass (a : Ω) : FiniteProb Ω where
  weight ω := bit (ω = a)
  nonneg ω := bit_nonneg _
  total := by simp [bit]
@[simp] theorem pointMass_expect (a : Ω) (f : Ω → ℝ) :
    (pointMass a).expect f = f a := by simp [pointMass, expect, bit]
@[simp] theorem pointMass_prob (a : Ω) (E : Ω → Prop) :
    (pointMass a).prob E = bit (E a) := pointMass_expect a _
def map (μ : FiniteProb Ω) (X : Ω → A) : FiniteProb A where
  weight a := μ.prob (fun ω => X ω = a)
  nonneg a := μ.prob_nonneg _
  total := by
    simp only [prob, expect]
    rw [Finset.sum_comm]
    simp [bit, μ.total]
theorem expect_map (μ : FiniteProb Ω) (X : Ω → A) (f : A → ℝ) :
    (μ.map X).expect f = μ.expect (fun ω => f (X ω)) := by
  simp only [expect, map, prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [bit]
theorem prob_map (μ : FiniteProb Ω) (X : Ω → A) (p : A → Prop) :
    (μ.map X).prob p = μ.prob (fun ω => p (X ω)) :=
  μ.expect_map X (fun a => bit (p a))
theorem map_weight_pos (μ : FiniteProb Ω) (X : Ω → A) {ω : Ω}
    (hω : 0 < μ.weight ω) : 0 < (μ.map X).weight (X ω) := by
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun v => μ.weight v * bit (X v = X ω))
    (fun v _ => mul_nonneg (μ.nonneg v) (bit_nonneg _)) (Finset.mem_univ ω)
  change μ.weight ω * bit (X ω = X ω) ≤ (μ.map X).weight (X ω) at h
  simp only [bit, ite_true, mul_one] at h
  exact lt_of_lt_of_le hω h
def entropy (μ : FiniteProb Ω) : ℝ := ∑ ω, Real.negMulLog (μ.weight ω)
def entropyOf (μ : FiniteProb Ω) (X : Ω → A) : ℝ := (μ.map X).entropy
def condEntropy (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) : ℝ :=
  μ.entropyOf (fun ω => (X ω, Y ω)) - μ.entropyOf Y
theorem entropy_nonneg (μ : FiniteProb Ω) : 0 ≤ μ.entropy :=
  Finset.sum_nonneg (fun ω _ => Real.negMulLog_nonneg (μ.nonneg ω) (μ.weight_le_one ω))
theorem entropyOf_eq_expect (μ : FiniteProb Ω) (X : Ω → A) :
    μ.entropyOf X = μ.expect (fun ω => -Real.log ((μ.map X).weight (X ω))) := by
  rw [← μ.expect_map X (fun a => -Real.log ((μ.map X).weight a))]
  simp [entropyOf, entropy, expect, Real.negMulLog, mul_neg]
theorem entropyOf_congr (μ : FiniteProb Ω) {X Y : Ω → A} (h : ∀ ω, X ω = Y ω) :
    μ.entropyOf X = μ.entropyOf Y := by
  congr 1
  exact funext h
def Dominated (P Q : FiniteProb Ω) : Prop :=
  ∀ ω, 0 < P.weight ω → 0 < Q.weight ω
def kl (P Q : FiniteProb Ω) : ℝ :=
  ∑ ω, P.weight ω * (Real.log (P.weight ω) - Real.log (Q.weight ω))
end FiniteProb
theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  by_cases hp0 : p = 0
  · simp [hp0, hq]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' := hs hp'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  rw [Real.log_div (ne_of_gt hq') hp0] at hlog
  have h := mul_le_mul_of_nonneg_left hlog hp
  field_simp at h
  nlinarith
namespace FiniteProb
variable {Ω : Type*} [Fintype Ω]
theorem kl_nonneg (P Q : FiniteProb Ω) (h : P.Dominated Q) : 0 ≤ P.kl Q := by
  have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) =>
    gibbs_term (P.nonneg ω) (Q.nonneg ω) (h ω))
  simpa [kl, Finset.sum_sub_distrib, P.total, Q.total] using hs
theorem weight_eq_zero_of_prob_zero (P : FiniteProb Ω) (E : Ω → Prop)
    (hE : P.prob E = 0) {ω : Ω} (hω : E ω) : P.weight ω = 0 := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun v => P.weight v * bit (E v))
    (fun v _ => mul_nonneg (P.nonneg v) (bit_nonneg _)) (Finset.mem_univ ω)
  change P.weight ω * bit (E ω) ≤ P.prob E at h
  simp only [bit, if_pos hω, mul_one, hE] at h
  exact le_antisymm h (P.nonneg ω)
theorem zero_event_le_kl (P Q : FiniteProb Ω) (h : P.Dominated Q)
    (E : Ω → Prop) (hE : P.prob E = 0) : Q.prob E ≤ P.kl Q := by
  have hpoint : ∀ ω, P.weight ω - Q.weight ω * bit (¬ E ω) ≤
      P.weight ω * (Real.log (P.weight ω) - Real.log (Q.weight ω)) := by
    intro ω
    by_cases he : E ω
    · have hp := P.weight_eq_zero_of_prob_zero E hE he
      simp [hp, bit, he]
    · simpa [bit, he] using gibbs_term (P.nonneg ω) (Q.nonneg ω) (h ω)
  have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpoint ω)
  change (∑ ω, (P.weight ω - Q.weight ω * bit (¬E ω))) ≤ P.kl Q at hs
  rw [Finset.sum_sub_distrib, P.total] at hs
  change 1 - Q.prob (fun ω => ¬E ω) ≤ P.kl Q at hs
  rw [Q.prob_not] at hs
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
theorem expect_congr_on_support (μ : FiniteProb Ω) (f g : Ω → ℝ)
    (h : ∀ ω, 0 < μ.weight ω → f ω = g ω) : μ.expect f = μ.expect g := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : μ.weight ω = 0
  · simp [hz]
  · rw [h ω (lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hz))]
theorem expect_mono_on_support (μ : FiniteProb Ω) (f g : Ω → ℝ)
    (h : ∀ ω, 0 < μ.weight ω → f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hz : μ.weight ω = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left
      (h ω (lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hz))) (μ.nonneg ω)
theorem entropyOf_comp_injective (μ : FiniteProb Ω) (X : Ω → A)
    (f : A → B) (hf : Function.Injective f) :
    μ.entropyOf (fun ω => f (X ω)) = μ.entropyOf X := by
  rw [entropyOf_eq_expect, entropyOf_eq_expect]
  apply μ.expect_congr
  intro ω
  apply congrArg (fun t : ℝ => -Real.log t)
  exact μ.prob_congr (fun v => hf.eq_iff)
theorem entropy_pair_comm (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) :
    μ.entropyOf (fun ω => (X ω, Y ω)) = μ.entropyOf (fun ω => (Y ω, X ω)) := by
  exact (μ.entropyOf_comp_injective (fun ω => (X ω, Y ω))
    (Equiv.prodComm A B) (Equiv.prodComm A B).injective).symm
theorem entropy_pair_assoc (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    μ.entropyOf (fun ω => ((X ω, Y ω), Z ω)) =
      μ.entropyOf (fun ω => (X ω, Y ω, Z ω)) := by
  exact (μ.entropyOf_comp_injective (fun ω => ((X ω, Y ω), Z ω))
    (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C).injective).symm
theorem entropy_deterministic_pair (μ : FiniteProb Ω) (Y : Ω → B) (f : B → A) :
    μ.entropyOf (fun ω => (f (Y ω), Y ω)) = μ.entropyOf Y := by
  apply μ.entropyOf_comp_injective Y (fun b => (f b, b))
  intro b c h
  exact congrArg Prod.snd h
theorem condEntropy_deterministic (μ : FiniteProb Ω) (Y : Ω → B) (f : B → A) :
    μ.condEntropy (fun ω => f (Y ω)) Y = 0 := by
  simp [condEntropy, entropy_deterministic_pair]
theorem pair_weight_le_right (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B)
    (a : A) (b : B) : (μ.map (fun ω => (X ω, Y ω))).weight (a,b) ≤
      (μ.map Y).weight b := by
  exact μ.prob_mono (fun _ h => congrArg Prod.snd h)
theorem pair_sum_left (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (b : B) :
    (∑ a, (μ.map (fun ω => (X ω, Y ω))).weight (a,b)) = (μ.map Y).weight b := by
  simp only [map, prob, expect]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : Y ω = b <;> simp [bit, Prod.ext_iff, h]
theorem pair_sum_right (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (a : A) :
    (∑ b, (μ.map (fun ω => (X ω, Y ω))).weight (a,b)) = (μ.map X).weight a := by
  simp only [map, prob, expect]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : X ω = a <;> simp [bit, Prod.ext_iff, h]
theorem condEntropy_nonneg (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) :
    0 ≤ μ.condEntropy X Y := by
  unfold condEntropy
  apply sub_nonneg.mpr
  rw [entropyOf_eq_expect, entropyOf_eq_expect]
  apply μ.expect_mono_on_support
  intro ω hω
  exact neg_le_neg (Real.log_le_log (μ.map_weight_pos (fun v => (X v, Y v)) hω)
    (μ.pair_weight_le_right X Y (X ω) (Y ω)))
def conditionalProduct (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    FiniteProb (A × B × C) where
  weight abc := (μ.map (fun ω => (X ω, Y ω))).weight (abc.1, abc.2.1) *
    (μ.map (fun ω => (Y ω, Z ω))).weight (abc.2.1, abc.2.2) /
      (μ.map Y).weight abc.2.1
  nonneg abc := div_nonneg (mul_nonneg (μ.prob_nonneg _) (μ.prob_nonneg _))
    (μ.prob_nonneg _)
  total := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b, (μ.map Y).weight b := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [← Finset.sum_div, ← Finset.mul_sum, μ.pair_sum_right Y Z,
          ← Finset.sum_mul, μ.pair_sum_left X Y]
        by_cases hb : (μ.map Y).weight b = 0
        · simp [hb]
        · exact mul_div_cancel_right₀ _ hb
      _ = 1 := (μ.map Y).total
theorem dominated_conditionalProduct (μ : FiniteProb Ω)
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    (μ.map (fun ω => (X ω, Y ω, Z ω))).Dominated (μ.conditionalProduct X Y Z) := by
  intro abc h
  have hxy : 0 < (μ.map (fun ω => (X ω, Y ω))).weight (abc.1,abc.2.1) :=
    lt_of_lt_of_le h (μ.prob_mono (fun _ he =>
      congrArg (fun p : A × B × C => (p.1,p.2.1)) he))
  have hyz : 0 < (μ.map (fun ω => (Y ω, Z ω))).weight abc.2 :=
    lt_of_lt_of_le h (μ.prob_mono (fun _ he => congrArg Prod.snd he))
  have hy : 0 < (μ.map Y).weight abc.2.1 :=
    lt_of_lt_of_le hxy (μ.pair_weight_le_right X Y abc.1 abc.2.1)
  exact div_pos (mul_pos hxy hyz) hy
theorem kl_conditionalProduct (μ : FiniteProb Ω)
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    (μ.map (fun ω => (X ω, Y ω, Z ω))).kl (μ.conditionalProduct X Y Z) =
      μ.entropyOf (fun ω => (X ω,Y ω)) + μ.entropyOf (fun ω => (Y ω,Z ω)) -
        μ.entropyOf Y - μ.entropyOf (fun ω => (X ω,Y ω,Z ω)) := by
  change (μ.map (fun ω => (X ω, Y ω, Z ω))).expect _ = _
  rw [μ.expect_map]
  simp only [entropyOf_eq_expect, ← expect_add, ← expect_sub]
  apply μ.expect_congr_on_support
  intro ω hω
  have hxy := ne_of_gt (μ.map_weight_pos (fun v => (X v,Y v)) hω)
  have hyz := ne_of_gt (μ.map_weight_pos (fun v => (Y v,Z v)) hω)
  have hy := ne_of_gt (μ.map_weight_pos Y hω)
  change Real.log _ - Real.log (_ * _ / _) = _
  rw [Real.log_div (mul_ne_zero hxy hyz) hy, Real.log_mul hxy hyz]
  ring
theorem entropy_submodular (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    μ.entropyOf Y + μ.entropyOf (fun ω => (X ω,Y ω,Z ω)) ≤
      μ.entropyOf (fun ω => (X ω,Y ω)) + μ.entropyOf (fun ω => (Y ω,Z ω)) := by
  have h := FiniteProb.kl_nonneg _ _ (μ.dominated_conditionalProduct X Y Z)
  rw [μ.kl_conditionalProduct] at h
  linarith
theorem conditioning_reduces (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    μ.condEntropy X (fun ω => (Y ω,Z ω)) ≤ μ.condEntropy X Y := by
  have h := μ.entropy_submodular X Y Z
  simp only [condEntropy]
  linarith
theorem condEntropy_chain (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    μ.condEntropy (fun ω => (X ω,Y ω)) Z =
      μ.condEntropy Y Z + μ.condEntropy X (fun ω => (Y ω,Z ω)) := by
  simp only [condEntropy, μ.entropy_pair_assoc]
  ring
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def massBudget (m p : ℝ) : ℝ := p * (1 + Real.log m) + Real.negMulLog p
@[simp] theorem massBudget_zero (m : ℝ) : massBudget m 0 = 0 := by
  simp [massBudget]
theorem massBudget_eq {m p : ℝ} (hm : 0 < m) (hp : 0 < p) :
    massBudget m p = p * Real.log (Real.exp 1 * m / p) := by
  rw [Real.log_div (mul_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt hm))
    (ne_of_gt hp), Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hm),
    Real.log_exp]
  simp [massBudget, Real.negMulLog]
  ring
theorem negMulLog_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    Real.negMulLog x ≤ -x * Real.log a + a - x := by
  have h := gibbs_term hx (le_of_lt ha) (fun _ => ha)
  simp only [Real.negMulLog]
  nlinarith
theorem sum_negMulLog_le {I : Type*} [Fintype I] [Nonempty I]
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, Real.negMulLog (x i)) ≤
      Real.negMulLog (∑ i, x i) + (∑ i, x i) * Real.log (Fintype.card I) := by
  let p := ∑ i, x i
  have hp : 0 ≤ p := Finset.sum_nonneg (fun i _ => hx i)
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  by_cases hp0 : p = 0
  · have hz (i : I) : x i = 0 := by
      have hi := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
      change x i ≤ p at hi
      exact le_antisymm (hp0 ▸ hi) (hx i)
    simp [hz]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    negMulLog_tangent (hx i) (div_pos hp' hc))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  change (∑ i, Real.negMulLog (x i)) ≤
    -p * Real.log (p / Fintype.card I) + Fintype.card I * (p / Fintype.card I) - p at hs
  rw [Real.log_div hp0 (ne_of_gt hc), mul_div_cancel₀ _ (ne_of_gt hc)] at hs
  change (∑ i, Real.negMulLog (x i)) ≤ Real.negMulLog p + p * Real.log (Fintype.card I)
  simp only [Real.negMulLog] at hs ⊢
  nlinarith
theorem FiniteProb.entropy_le_log_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (μ : FiniteProb Ω) : μ.entropy ≤ Real.log (Fintype.card Ω) := by
  simpa [FiniteProb.entropy, μ.total] using sum_negMulLog_le μ.weight μ.nonneg
theorem sum_massBudget_le {I : Type*} [Fintype I] [Nonempty I]
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {m : ℝ} (hm : 0 < m) :
    (∑ i, massBudget m (x i)) ≤ massBudget (m * Fintype.card I) (∑ i, x i) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs := sum_negMulLog_le x hx
  simp only [massBudget, Finset.sum_add_distrib, ← Finset.sum_mul,
    Real.log_mul (ne_of_gt hm) hc]
  nlinarith
theorem massBudget_mono {m x y : ℝ} (hm : 1 ≤ m)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : massBudget m x ≤ massBudget m y := by
  have hy0 : 0 ≤ y := hx.trans hxy
  by_cases hyz : y = 0
  · have hxz : x = 0 := le_antisymm (hyz ▸ hxy) hx
    simp [hxz, hyz]
  have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
  have ht := negMulLog_tangent hx hyp
  have hlogy : Real.log y ≤ 0 := Real.log_nonpos hy0 hy
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hprod : 0 ≤ (y - x) * (Real.log m - Real.log y) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hlogy.trans hlogm))
  simp only [massBudget, Real.negMulLog] at ht ⊢
  nlinarith
theorem joint_conflict_budget {I : Type*} [Fintype I] [Nonempty I]
    (x w : I → ℝ) {D m p : ℝ}
    (hD : 0 < D) (hm : 1 ≤ m) (hx : ∀ i, 0 ≤ x i)
    (hp : p ≤ 1) (hmass : ∑ i, x i ≤ p)
    (hw : ∀ i, w i ≤ 2 * massBudget m (x i) / D) :
    (∑ i, w i) ≤ 2 * massBudget (m * Fintype.card I) p / D := by
  have hc : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hm' : 1 ≤ m * Fintype.card I := one_le_mul_of_one_le_of_one_le hm hc
  have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
  have hb := (sum_massBudget_le x hx (lt_of_lt_of_le zero_lt_one hm)).trans
    (massBudget_mono hm' hsum hmass hp)
  calc
    _ ≤ ∑ i, 2 * massBudget m (x i) / D := Finset.sum_le_sum (fun i _ => hw i)
    _ = 2 * (∑ i, massBudget m (x i)) / D := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hD.le
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem sum_negMulLog_support_le {A : Type*} [Fintype A]
    (x : A → ℝ) (hx : ∀ a, 0 ≤ x a) (S : Finset A) {m : ℝ}
    (hm : 0 < m) (hcard : (S.card : ℝ) ≤ m)
    (hsupport : ∀ a, a ∉ S → x a = 0) :
    (∑ a, Real.negMulLog (x a)) ≤
      Real.negMulLog (∑ a, x a) + (∑ a, x a) * Real.log m := by
  let p := ∑ a, x a
  have hp : 0 ≤ p := Finset.sum_nonneg (fun a _ => hx a)
  have hsum : (∑ a ∈ S, x a) = p := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ ha
    exact hsupport a ha
  have hentropy : (∑ a ∈ S, Real.negMulLog (x a)) = ∑ a, Real.negMulLog (x a) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro a _ ha
    simp [hsupport a ha]
  by_cases hp0 : p = 0
  · have hz (a : A) : x a = 0 := by
      have h := Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ a)
      change x a ≤ p at h
      exact le_antisymm (hp0 ▸ h) (hx a)
    simp [hz]
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have ht := Finset.sum_le_sum (s := S) (fun a _ => negMulLog_tangent (hx a) (div_pos hpp hm))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, hsum, hentropy] at ht
  have hc := mul_le_mul_of_nonneg_right hcard (le_of_lt (div_pos hpp hm))
  rw [mul_div_cancel₀ _ (ne_of_gt hm)] at hc
  rw [Real.log_div hp0 (ne_of_gt hm)] at ht
  change (∑ a, Real.negMulLog (x a)) ≤ Real.negMulLog p + p * Real.log m
  simp only [Real.negMulLog] at ht ⊢
  nlinarith
namespace FiniteProb
variable {A : Type*} [Fintype A]
theorem occupied_mass (μ : FiniteProb (Option A)) :
    (∑ a, μ.weight (some a)) = μ.prob (fun a => a ≠ none) := by
  simp [prob, expect, Fintype.sum_option, bit]
theorem empty_mass (μ : FiniteProb (Option A)) :
    μ.weight none = 1 - μ.prob (fun a => a ≠ none) := by
  have ht := μ.total
  rw [Fintype.sum_option, μ.occupied_mass] at ht
  linarith
theorem rare_entropy_le (μ : FiniteProb (Option A)) (S : Finset A) {m : ℝ}
    (hm : 0 < m) (hcard : (S.card : ℝ) ≤ m)
    (hsupport : ∀ a, a ∉ S → μ.weight (some a) = 0) :
    μ.entropy ≤ massBudget m (μ.prob (fun a => a ≠ none)) := by
  have hs := sum_negMulLog_support_le (fun a => μ.weight (some a))
    (fun a => μ.nonneg _) S hm hcard hsupport
  rw [μ.occupied_mass] at hs
  have he := negMulLog_tangent (μ.nonneg none) (show (0:ℝ) < 1 by norm_num)
  simp only [Real.log_one, mul_zero, neg_zero, zero_add, μ.empty_mass] at he
  unfold entropy
  rw [Fintype.sum_option]
  simp only [massBudget]
  rw [μ.empty_mass]
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
def given (μ : FiniteProb Ω) (Y : Ω → B) (b : B) : FiniteProb Ω :=
  if hb : 0 < (μ.map Y).weight b then
    { weight := fun ω => μ.weight ω * bit (Y ω = b) / (μ.map Y).weight b
      nonneg := fun ω => div_nonneg (mul_nonneg (μ.nonneg ω) (bit_nonneg _)) hb.le
      total := by
        rw [← Finset.sum_div]
        change (μ.map Y).weight b / (μ.map Y).weight b = 1
        exact div_self (ne_of_gt hb) }
  else μ
theorem given_weight (μ : FiniteProb Ω) (Y : Ω → B) (b : B)
    (hb : 0 < (μ.map Y).weight b) (ω : Ω) :
    (μ.given Y b).weight ω = μ.weight ω * bit (Y ω = b) / (μ.map Y).weight b := by
  simp [given, hb]
theorem weighted_given_expect (μ : FiniteProb Ω) (Y : Ω → B) (b : B) (f : Ω → ℝ) :
    (μ.map Y).weight b * (μ.given Y b).expect f =
      μ.expect (fun ω => bit (Y ω = b) * f ω) := by
  by_cases hb : 0 < (μ.map Y).weight b
  · simp only [expect, given_weight μ Y b hb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    field_simp
    try ring
  · have hb0 : (μ.map Y).weight b = 0 :=
      le_antisymm (le_of_not_gt hb) ((μ.map Y).nonneg b)
    rw [hb0, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hω : Y ω = b
    · have hz := μ.weight_eq_zero_of_prob_zero (fun ω => Y ω = b) hb0 hω
      simp [hz]
    · simp [bit, hω]
theorem total_conditional_expectation (μ : FiniteProb Ω) (Y : Ω → B) (f : Ω → ℝ) :
    (∑ b, (μ.map Y).weight b * (μ.given Y b).expect f) = μ.expect f := by
  simp only [μ.weighted_given_expect]
  rw [← μ.expect_sum]
  apply μ.expect_congr
  intro ω
  simp [bit]
theorem given_pair_mass (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) (a : A) (b : B)
    (hb : 0 < (μ.map Y).weight b) :
    ((μ.given Y b).map X).weight a =
      (μ.map (fun ω => (X ω,Y ω))).weight (a,b) / (μ.map Y).weight b := by
  change (∑ ω, (μ.given Y b).weight ω * bit (X ω = a)) = _
  simp only [μ.given_weight Y b hb]
  change _ = (∑ ω, μ.weight ω * bit ((X ω,Y ω) = (a,b))) / _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hx : X ω = a <;> by_cases hy : Y ω = b <;>
    simp [bit, Prod.ext_iff, hx, hy]
theorem condEntropy_eq_average (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) :
    μ.condEntropy X Y =
      ∑ b, (μ.map Y).weight b * (μ.given Y b).entropyOf X := by
  simp only [entropyOf_eq_expect, μ.weighted_given_expect]
  rw [← μ.expect_sum]
  simp only [condEntropy, entropyOf_eq_expect, ← μ.expect_sub]
  apply μ.expect_congr_on_support
  intro ω hω
  simp only [bit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hy := μ.map_weight_pos Y hω
  have hxy := μ.map_weight_pos (fun v => (X v,Y v)) hω
  rw [μ.given_pair_mass X Y (X ω) (Y ω) hy,
    Real.log_div (ne_of_gt hxy) (ne_of_gt hy)]
  ring
theorem expect_massBudget_le (μ : FiniteProb Ω) (x : Ω → ℝ)
    (hx : ∀ ω, 0 ≤ x ω) (m : ℝ) :
    μ.expect (fun ω => massBudget m (x ω)) ≤ massBudget m (μ.expect x) := by
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := μ.weight) (p := x)
    (fun ω _ => μ.nonneg ω) μ.total (fun ω _ => hx ω)
  simp only [smul_eq_mul] at hj
  simp only [massBudget, expect, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul]
  linarith
theorem conditional_rare_entropy_le (μ : FiniteProb Ω) (X : Ω → Option A)
    (Y : Ω → B) (S : B → Finset A) {m : ℝ} (hm : 0 < m)
    (hcard : ∀ b, ((S b).card : ℝ) ≤ m)
    (hsupport : ∀ b, 0 < (μ.map Y).weight b → ∀ a, a ∉ S b →
      ((μ.given Y b).map X).weight (some a) = 0) :
    μ.condEntropy X Y ≤ massBudget m (μ.prob (fun ω => X ω ≠ none)) := by
  rw [μ.condEntropy_eq_average X Y]
  have hpoint (b : B) : (μ.map Y).weight b * (μ.given Y b).entropyOf X ≤
      (μ.map Y).weight b * massBudget m ((μ.given Y b).prob (fun ω => X ω ≠ none)) := by
    by_cases hb : 0 < (μ.map Y).weight b
    · have h := ((μ.given Y b).map X).rare_entropy_le (S b) hm (hcard b) (hsupport b hb)
      rw [(μ.given Y b).prob_map] at h
      exact mul_le_mul_of_nonneg_left h hb.le
    · have hb0 := le_antisymm (le_of_not_gt hb) ((μ.map Y).nonneg b)
      simp [hb0]
  have hs := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpoint b)
  have hj := (μ.map Y).expect_massBudget_le
    (fun b => (μ.given Y b).prob (fun ω => X ω ≠ none))
    (fun b => (μ.given Y b).prob_nonneg _) m
  have ht := μ.total_conditional_expectation Y (fun ω => bit (X ω ≠ none))
  change (μ.map Y).expect (fun b => (μ.given Y b).prob (fun ω => X ω ≠ none)) = _ at ht
  rw [ht] at hj
  exact hs.trans hj
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C Y Z : Type*}
  [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype Y] [Fintype Z]
def projectedPair (μ : FiniteProb Ω) (F : Ω → C) (U : Ω → A) (V : Ω → B)
    (y : C → Y) (z : C → Z) : FiniteProb (C × A × B) where
  weight t := (μ.map F).weight t.1 *
    ((μ.given (fun ω => y (F ω)) (y t.1)).map U).weight t.2.1 *
      ((μ.given (fun ω => z (F ω)) (z t.1)).map V).weight t.2.2
  nonneg t := mul_nonneg (mul_nonneg ((μ.map F).nonneg _)
    (((μ.given _ _).map U).nonneg _)) (((μ.given _ _).map V).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, FiniteProb.total, mul_one]
theorem dominated_projectedPair (μ : FiniteProb Ω)
    (F : Ω → C) (U : Ω → A) (V : Ω → B) (y : C → Y) (z : C → Z) :
    (μ.map (fun ω => (F ω,U ω,V ω))).Dominated (μ.projectedPair F U V y z) := by
  intro t ht
  have hf : 0 < (μ.map F).weight t.1 :=
    lt_of_lt_of_le ht (μ.prob_mono (fun _ h => congrArg Prod.fst h))
  have huy : 0 < (μ.map (fun ω => (U ω,y (F ω)))).weight (t.2.1,y t.1) :=
    lt_of_lt_of_le ht (μ.prob_mono (fun _ h =>
      congrArg (fun v : C × A × B => (v.2.1,y v.1)) h))
  have hvz : 0 < (μ.map (fun ω => (V ω,z (F ω)))).weight (t.2.2,z t.1) :=
    lt_of_lt_of_le ht (μ.prob_mono (fun _ h =>
      congrArg (fun v : C × A × B => (v.2.2,z v.1)) h))
  have hy := lt_of_lt_of_le huy (μ.pair_weight_le_right U (fun ω => y (F ω)) _ _)
  have hz := lt_of_lt_of_le hvz (μ.pair_weight_le_right V (fun ω => z (F ω)) _ _)
  change 0 < _ * _ * _
  rw [μ.given_pair_mass U _ _ _ hy, μ.given_pair_mass V _ _ _ hz]
  exact mul_pos (mul_pos hf (div_pos huy hy)) (div_pos hvz hz)
theorem kl_projectedPair (μ : FiniteProb Ω)
    (F : Ω → C) (U : Ω → A) (V : Ω → B) (y : C → Y) (z : C → Z) :
    (μ.map (fun ω => (F ω,U ω,V ω))).kl (μ.projectedPair F U V y z) =
      μ.condEntropy U (fun ω => y (F ω)) + μ.condEntropy V (fun ω => z (F ω)) -
        μ.condEntropy (fun ω => (U ω,V ω)) F := by
  change (μ.map (fun ω => (F ω,U ω,V ω))).expect _ = _
  rw [μ.expect_map]
  simp only [condEntropy, μ.entropy_pair_comm (fun ω => (U ω,V ω)) F,
    entropyOf_eq_expect, ← expect_sub, ← expect_add]
  apply μ.expect_congr_on_support
  intro ω hω
  have hf := μ.map_weight_pos F hω
  have hy := μ.map_weight_pos (fun v => y (F v)) hω
  have hz := μ.map_weight_pos (fun v => z (F v)) hω
  have huy := μ.map_weight_pos (fun v => (U v,y (F v))) hω
  have hvz := μ.map_weight_pos (fun v => (V v,z (F v))) hω
  change Real.log _ - Real.log (_ * _ * _) = _
  rw [μ.given_pair_mass U _ _ _ hy, μ.given_pair_mass V _ _ _ hz]
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hf) (ne_of_gt (div_pos huy hy)))
      (ne_of_gt (div_pos hvz hz)),
    Real.log_mul (ne_of_gt hf) (ne_of_gt (div_pos huy hy)),
    Real.log_div (ne_of_gt huy) (ne_of_gt hy),
    Real.log_div (ne_of_gt hvz) (ne_of_gt hz)]
  ring
theorem direct_projection_zero_event (μ : FiniteProb Ω)
    (F : Ω → C) (U : Ω → A) (V : Ω → B) (y : C → Y) (z : C → Z)
    (E : C × A × B → Prop) {D K : ℝ} (hD : 0 < D)
    (hsym : μ.condEntropy V (fun ω => z (F ω)) = μ.condEntropy U (fun ω => y (F ω)))
    (htree : (D-1) * μ.condEntropy U (fun ω => y (F ω)) + K ≤
      D/2 * μ.condEntropy (fun ω => (U ω,V ω)) F)
    (hzero : (μ.map (fun ω => (F ω,U ω,V ω))).prob E = 0) :
    (μ.projectedPair F U V y z).prob E ≤
      2 * (μ.condEntropy U (fun ω => y (F ω)) - K) / D := by
  have he := FiniteProb.zero_event_le_kl _ _
    (μ.dominated_projectedPair F U V y z) E hzero
  rw [μ.kl_projectedPair, hsym] at he
  apply (le_div_iff₀ hD).mpr
  have hm := mul_le_mul_of_nonneg_right he hD.le
  nlinarith
theorem direct_projection_rare_bound (μ : FiniteProb Ω)
    (F : Ω → C) (U : Ω → Option A) (V : Ω → Option B) (y : C → Y) (z : C → Z)
    (S : Y → Finset A) (E : C × Option A × Option B → Prop) {D m K : ℝ}
    (hD : 0 < D) (hm : 0 < m) (hK : 0 ≤ K)
    (hcard : ∀ b, ((S b).card : ℝ) ≤ m)
    (hsupport : ∀ b, 0 < (μ.map (fun ω => y (F ω))).weight b → ∀ a, a ∉ S b →
      ((μ.given (fun ω => y (F ω)) b).map U).weight (some a) = 0)
    (hsym : μ.condEntropy V (fun ω => z (F ω)) = μ.condEntropy U (fun ω => y (F ω)))
    (htree : (D-1) * μ.condEntropy U (fun ω => y (F ω)) + K ≤
      D/2 * μ.condEntropy (fun ω => (U ω,V ω)) F)
    (hzero : (μ.map (fun ω => (F ω,U ω,V ω))).prob E = 0) :
    (μ.projectedPair F U V y z).prob E ≤
      2 * massBudget m (μ.prob (fun ω => U ω ≠ none)) / D := by
  have he := μ.direct_projection_zero_event F U V y z E hD hsym htree hzero
  have hs := μ.conditional_rare_entropy_le U (fun ω => y (F ω)) S hm hcard hsupport
  apply he.trans
  apply div_le_div_of_nonneg_right _ hD.le
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
theorem expect_mul_given (μ : FiniteProb Ω) (Z : Ω → A) (g : A → ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => g (Z ω) * (μ.given Z (Z ω)).expect f) =
      μ.expect (fun ω => g (Z ω) * f ω) := by
  rw [← μ.expect_map Z (fun a => g a * (μ.given Z a).expect f)]
  change (∑ a, (μ.map Z).weight a * (g a * (μ.given Z a).expect f)) = _
  calc
    _ = ∑ a, g a * μ.expect (fun ω => bit (Z ω = a) * f ω) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← μ.weighted_given_expect]
      ring
    _ = μ.expect (fun ω => ∑ a, g a * (bit (Z ω = a) * f ω)) := by
      simp only [← μ.expect_mul, ← μ.expect_sum]
    _ = _ := by
      apply μ.expect_congr
      intro ω
      simp [bit]
theorem given_pullout (μ : FiniteProb Ω) (Y : Ω → B) (b : B)
    (hb : 0 < (μ.map Y).weight b) (g : B → ℝ) (f : Ω → ℝ) :
    (μ.given Y b).expect (fun ω => g (Y ω) * f ω) = g b * (μ.given Y b).expect f := by
  apply mul_left_cancel₀ (ne_of_gt hb)
  rw [μ.weighted_given_expect]
  calc
    _ = g b * μ.expect (fun ω => bit (Y ω = b) * f ω) := by
      rw [← μ.expect_mul]
      apply μ.expect_congr
      intro ω
      by_cases h : Y ω = b <;> simp [bit, h, mul_assoc]
    _ = _ := by rw [← μ.weighted_given_expect]; ring
theorem given_tower (μ : FiniteProb Ω) (Z : Ω → A) (coarse : A → B) (b : B)
    (hb : 0 < (μ.map (fun ω => coarse (Z ω))).weight b) (f : Ω → ℝ) :
    (μ.given (fun ω => coarse (Z ω)) b).expect
        (fun ω => (μ.given Z (Z ω)).expect f) =
      (μ.given (fun ω => coarse (Z ω)) b).expect f := by
  apply mul_left_cancel₀ (ne_of_gt hb)
  rw [μ.weighted_given_expect, μ.weighted_given_expect]
  exact μ.expect_mul_given Z (fun a => bit (coarse a = b)) f
theorem filtered_tower (μ : FiniteProb Ω) (Z : Ω → A) (coarse : A → B) (b : B)
    (hb : 0 < (μ.map (fun ω => coarse (Z ω))).weight b)
    (keep : B → Prop) (f : Ω → ℝ) :
    (μ.given (fun ω => coarse (Z ω)) b).expect
        (fun ω => bit (keep (coarse (Z ω))) * (μ.given Z (Z ω)).expect f) =
      bit (keep b) * (μ.given (fun ω => coarse (Z ω)) b).expect f := by
  rw [μ.given_pullout _ b hb (fun b => bit (keep b)), μ.given_tower Z coarse b hb f]
theorem classified_mass_sum (μ : FiniteProb Ω) {I : Type*} [Fintype I]
    (occupied : Ω → Prop) (classify : Ω → I) :
    (∑ i, μ.prob (fun ω => occupied ω ∧ classify ω = i)) = μ.prob occupied := by
  unfold prob
  rw [← μ.expect_sum]
  apply μ.expect_congr
  intro ω
  by_cases h : occupied ω <;> simp [bit, h]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def selectedConflict {C A B : Type*} (E : C → A → B → Prop)
    (t : C × Option A × Option B) : Prop :=
  match t.2.1, t.2.2 with
  | some a, some b => E t.1 a b
  | _, _ => False
def classifiedOutput {Ω I A : Type*} (U : Ω → Option A) (classify : Ω → I) (i : I) :
    Ω → Option A := fun ω => if classify ω = i then U ω else none
theorem classified_conflict_subset {Ω I A B C : Type*}
    (U : Ω → Option A) (V : Ω → Option B) (cu cv : Ω → I) (i : I)
    (F : Ω → C) (E : C → A → B → Prop) (ω : Ω) :
    selectedConflict E (F ω, classifiedOutput U cu i ω, classifiedOutput V cv i ω) →
      selectedConflict E (F ω,U ω,V ω) := by
  by_cases hu : cu ω = i <;> by_cases hv : cv ω = i
  · simp [classifiedOutput, hu, hv]
  · cases hU : U ω <;> simp [classifiedOutput, hu, hv, selectedConflict, hU]
  · simp [classifiedOutput, hu, hv, selectedConflict]
  · simp [classifiedOutput, hu, hv, selectedConflict]
namespace FiniteProb
variable {Ω I A B C Y Z : Type*}
  [Fintype Ω] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [Fintype Y] [Fintype Z]
omit [Fintype A] in
theorem classified_occupancy_sum (μ : FiniteProb Ω)
    (U : Ω → Option A) (c : Ω → I) :
    (∑ i, μ.prob (fun ω => classifiedOutput U c i ω ≠ none)) =
      μ.prob (fun ω => U ω ≠ none) := by
  convert μ.classified_mass_sum (fun ω => U ω ≠ none) c using 1
  apply Finset.sum_congr rfl
  intro i _
  apply μ.prob_congr
  intro ω
  by_cases h : c ω = i <;> simp [classifiedOutput, h]
omit [Fintype I] in
theorem classified_zero_conflict (μ : FiniteProb Ω)
    (U : Ω → Option A) (V : Ω → Option B) (cu cv : Ω → I) (i : I)
    (F : Ω → C) (E : C → A → B → Prop)
    (hz : μ.prob (fun ω => selectedConflict E (F ω,U ω,V ω)) = 0) :
    (μ.map (fun ω => (F ω,classifiedOutput U cu i ω,classifiedOutput V cv i ω))).prob
      (selectedConflict E) = 0 := by
  rw [μ.prob_map]
  apply le_antisymm _ (μ.prob_nonneg _)
  calc
    _ ≤ μ.prob (fun ω => selectedConflict E (F ω,U ω,V ω)) :=
      μ.prob_mono (classified_conflict_subset U V cu cv i F E)
    _ = 0 := hz
theorem classified_projected_budget [Nonempty I] (μ : FiniteProb Ω)
    (U : Ω → Option A) (V : Ω → Option B) (cu cv : Ω → I)
    (F : I → Ω → C) (y : I → C → Y) (z : I → C → Z)
    (S : I → Y → Finset A) (E : C → A → B → Prop) {D m p : ℝ}
    (hD : 0 < D) (hm : 1 ≤ m) (hp : p ≤ 1)
    (hmass : μ.prob (fun ω => U ω ≠ none) ≤ p)
    (hzero : ∀ i, μ.prob (fun ω => selectedConflict E (F i ω,U ω,V ω)) = 0)
    (hcard : ∀ i b, ((S i b).card : ℝ) ≤ m)
    (hsupport : ∀ i b, 0 < (μ.map (fun ω => y i (F i ω))).weight b →
      ∀ a, a ∉ S i b →
        ((μ.given (fun ω => y i (F i ω)) b).map (classifiedOutput U cu i)).weight (some a) = 0)
    (hsym : ∀ i, μ.condEntropy (classifiedOutput V cv i) (fun ω => z i (F i ω)) =
      μ.condEntropy (classifiedOutput U cu i) (fun ω => y i (F i ω)))
    (htree : ∀ i, (D-1) * μ.condEntropy (classifiedOutput U cu i) (fun ω => y i (F i ω)) ≤
      D/2 * μ.condEntropy (fun ω => (classifiedOutput U cu i ω,classifiedOutput V cv i ω)) (F i)) :
    (∑ i, (μ.projectedPair (F i) (classifiedOutput U cu i) (classifiedOutput V cv i)
      (y i) (z i)).prob (selectedConflict E)) ≤ 2 * massBudget (m * Fintype.card I) p / D := by
  apply joint_conflict_budget
    (fun i => μ.prob (fun ω => classifiedOutput U cu i ω ≠ none)) _
    hD hm (fun i => μ.prob_nonneg _) hp
  · rw [μ.classified_occupancy_sum]
    exact hmass
  · intro i
    exact μ.direct_projection_rare_bound (F i) (classifiedOutput U cu i)
      (classifiedOutput V cv i) (y i) (z i) (S i) (selectedConflict E)
      hD (lt_of_lt_of_le zero_lt_one hm) (le_refl 0) (hcard i) (hsupport i)
      (hsym i) (by simpa using htree i) (μ.classified_zero_conflict U V cu cv i (F i) E (hzero i))
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
variable {A : Type*} [Fintype A]
theorem exists_bestList (w : A → ℝ) (m : ℕ) :
    ∃ B : Finset A, B.card ≤ m ∧ ∀ S : Finset A, S.card ≤ m →
      (∑ a ∈ S, w a) ≤ ∑ a ∈ B, w a := by
  let choices := Finset.univ.powerset.filter (fun S : Finset A => S.card ≤ m)
  have he : (∅ : Finset A) ∈ choices := by simp [choices]
  obtain ⟨B, hB, hmax⟩ := choices.exists_max_image (fun S => ∑ a ∈ S, w a) ⟨∅,he⟩
  refine ⟨B, (Finset.mem_filter.mp hB).2, ?_⟩
  intro S hS
  exact hmax S (by simp [choices, hS])
def bestList (w : A → ℝ) (m : ℕ) : Finset A := (exists_bestList w m).choose
theorem bestList_card (w : A → ℝ) (m : ℕ) : (bestList w m).card ≤ m :=
  (exists_bestList w m).choose_spec.1
theorem bestList_optimal (w : A → ℝ) (m : ℕ) (S : Finset A) (hS : S.card ≤ m) :
    (∑ a ∈ S, w a) ≤ ∑ a ∈ bestList w m, w a :=
  (exists_bestList w m).choose_spec.2 S hS
theorem bestList_exchange (w : A → ℝ) (m : ℕ) {a b : A}
    (ha : a ∉ bestList w m) (hb : b ∈ bestList w m) : w a ≤ w b := by
  let B := bestList w m
  have hab : a ∉ B.erase b := fun h => ha (Finset.mem_erase.mp h).2
  have hc : (insert a (B.erase b)).card ≤ m := by
    rw [Finset.card_insert_of_notMem hab, Finset.card_erase_of_mem hb]
    have hB := bestList_card w m
    have hpos := Finset.card_pos.mpr ⟨b,hb⟩
    dsimp [B] at *
    omega
  have h := bestList_optimal w m (insert a (B.erase b)) hc
  rw [Finset.sum_insert hab] at h
  have he := Finset.sum_erase_add B w hb
  change (∑ x ∈ B.erase b, w x) + w b = ∑ x ∈ bestList w m, w x at he
  linarith
theorem bestList_outside_zero_of_card_lt (w : A → ℝ) (m : ℕ)
    (hw : ∀ a, 0 ≤ w a) (hc : (bestList w m).card < m) {a : A}
    (ha : a ∉ bestList w m) : w a = 0 := by
  have hi : (insert a (bestList w m)).card ≤ m := by
    rw [Finset.card_insert_of_notMem ha]
    omega
  have h := bestList_optimal w m _ hi
  rw [Finset.sum_insert ha] at h
  exact le_antisymm (by linarith) (hw a)
theorem bestList_outside_le (w : A → ℝ) (m : ℕ) (hm : 0 < m)
    (hw : ∀ a, 0 ≤ w a) {a : A} (ha : a ∉ bestList w m) :
    w a ≤ (∑ b, w b) / (m : ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  by_cases hc : (bestList w m).card = m
  · have hs : (m:ℝ)*w a ≤ ∑ b ∈ bestList w m, w b := by
      calc
        _ = ∑ _b ∈ bestList w m, w a := by simp [hc]
        _ ≤ _ := Finset.sum_le_sum (fun b hb => bestList_exchange w m ha hb)
    have hall := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (bestList w m))
      (fun b _ _ => hw b)
    apply (le_div_iff₀ hm').mpr
    nlinarith [hs.trans hall]
  · have hc' : (bestList w m).card < m := lt_of_le_of_ne (bestList_card w m) hc
    rw [bestList_outside_zero_of_card_lt w m hw hc' ha]
    exact div_nonneg (Finset.sum_nonneg (fun b _ => hw b)) hm'.le
namespace FiniteProb
def outputList (μ : FiniteProb (Option A)) (m : ℕ) : Finset A :=
  bestList (fun a => μ.weight (some a)) m
def listTail (μ : FiniteProb (Option A)) (S : Finset A) : ℝ :=
  ∑ a ∈ Finset.univ \ S, μ.weight (some a)
def tail (μ : FiniteProb (Option A)) (m : ℕ) : ℝ := μ.listTail (μ.outputList m)
theorem listTail_eq (μ : FiniteProb (Option A)) (S : Finset A) :
    μ.listTail S = μ.prob (fun a => a ≠ none) - ∑ a ∈ S, μ.weight (some a) := by
  have h := Finset.sum_sdiff (f := fun a => μ.weight (some a)) (Finset.subset_univ S)
  rw [μ.occupied_mass] at h
  change μ.listTail S + (∑ a ∈ S, μ.weight (some a)) = _ at h
  linarith
theorem listTail_nonneg (μ : FiniteProb (Option A)) (S : Finset A) : 0 ≤ μ.listTail S :=
  Finset.sum_nonneg (fun a _ => μ.nonneg (some a))
theorem listTail_le_one (μ : FiniteProb (Option A)) (S : Finset A) : μ.listTail S ≤ 1 := by
  rw [μ.listTail_eq]
  have h := Finset.sum_nonneg (s := S) (fun a _ => μ.nonneg (some a))
  linarith [μ.prob_le_one (fun a => a ≠ none)]
theorem tail_minimal (μ : FiniteProb (Option A)) (m : ℕ) (S : Finset A) (hS : S.card ≤ m) :
    μ.tail m ≤ μ.listTail S := by
  unfold tail
  rw [μ.listTail_eq, μ.listTail_eq]
  have h := bestList_optimal (fun a => μ.weight (some a)) m S hS
  exact sub_le_sub_left h _
theorem outside_outputList_le (μ : FiniteProb (Option A)) (m : ℕ) (hm : 0 < m)
    {a : A} (ha : a ∉ μ.outputList m) : μ.weight (some a) ≤ 1/(m:ℝ) := by
  have h := bestList_outside_le (fun a => μ.weight (some a)) m hm (fun a => μ.nonneg _) ha
  rw [μ.occupied_mass] at h
  exact h.trans (div_le_div_of_nonneg_right (μ.prob_le_one _) (Nat.cast_nonneg _))
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem directed_blocks_disjoint {K : Type*} (P : Set K) :
    Disjoint (P ×ˢ Pᶜ) (Pᶜ ×ˢ P) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hy.1 hx.1
def sumSplit {I A : Type*} [Fintype I] [AddCommGroup A] (j : I) :
    (I → A) ≃ A × ({i : I // i ≠ j} → A) :=
  (Equiv.funSplitAt j A).trans
    { toFun := fun x => (x.1 + ∑ i, x.2 i, x.2)
      invFun := fun x => (x.1 - ∑ i, x.2 i, x.2)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp }
theorem sumSplit_first {I A : Type*} [Fintype I] [AddCommGroup A]
    (j : I) (x : I → A) : (sumSplit j x).1 = ∑ i, x i := by
  exact (Fintype.sum_eq_add_sum_subtype_ne x j).symm
def jointSumSplit {V I A : Type*} [Fintype I] [AddCommGroup A] (j : I) :
    (V → I → A) ≃ (V → A) × (V → {i : I // i ≠ j} → A) where
  toFun x := (fun v => (sumSplit j (x v)).1, fun v => (sumSplit j (x v)).2)
  invFun x v := (sumSplit j).symm (x.1 v, x.2 v)
  left_inv x := by
    funext v
    exact (sumSplit j).symm_apply_apply (x v)
  right_inv x := by
    apply Prod.ext <;> funext v
    · exact congrArg Prod.fst ((sumSplit j).apply_symm_apply (x.1 v, x.2 v))
    · exact congrArg Prod.snd ((sumSplit j).apply_symm_apply (x.1 v, x.2 v))
theorem jointSumSplit_first {V I A : Type*} [Fintype I] [AddCommGroup A]
    (j : I) (x : V → I → A) : (jointSumSplit j x).1 = fun v => ∑ i, x v i := by
  funext v
  exact sumSplit_first j (x v)
theorem uniform_first_coordinate {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Nonempty Ω] [Nonempty B]
    (e : Ω ≃ A × B) (a : A) :
    (FiniteProb.uniform Ω).prob (fun x => (e x).1 = a) =
      1 / (Fintype.card A : ℝ) := by
  let ef : {x : Ω // (e x).1 = a} ≃ B :=
    { toFun := fun x => (e x).2
      invFun := fun b => ⟨e.symm (a, b), by simp⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply e.injective
        simp only [Equiv.apply_symm_apply]
        exact Prod.ext x.property.symm rfl
      right_inv := by intro b; simp }
  rw [FiniteProb.uniform_prob_eq_card]
  have hf : Fintype.card {x : Ω // (e x).1 = a} = Fintype.card B := Fintype.card_congr ef
  have hΩ : Fintype.card Ω = Fintype.card A * Fintype.card B := by
    simpa using Fintype.card_congr e
  rw [hf, hΩ, Nat.cast_mul]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [one_mul] using (mul_div_mul_right (1 : ℝ) (Fintype.card A : ℝ) hB)
theorem outgoing_sums_jointly_uniform {V I A : Type*}
    [Fintype V] [Fintype I] [Fintype A] [AddCommGroup A]
    (j : I) (target : V → A) :
    (FiniteProb.uniform (V → I → A)).prob
      (fun x => (fun v => ∑ i, x v i) = target) =
        1 / (Fintype.card (V → A) : ℝ) := by
  have h := uniform_first_coordinate (jointSumSplit (V := V) (A := A) j) target
  simpa only [jointSumSplit_first] using h
theorem outgoing_sum_branch_invariant {I A : Type*} [Fintype I] [AddCommGroup A]
    (e : Equiv.Perm I) (x : I → A) : (∑ i, x (e i)) = ∑ i, x i :=
  Equiv.sum_comp e x
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {M A B : Type*} [Fintype M] [Fintype A] [Fintype B]
def product (P : FiniteProb A) (Q : FiniteProb B) : FiniteProb (A × B) where
  weight ab := P.weight ab.1 * Q.weight ab.2
  nonneg ab := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, P.total, Q.total]
theorem product_conflict_probability (μ : FiniteProb M)
    (P : FiniteProb (Option A)) (Q : FiniteProb (Option B))
    (E : M → A → B → Prop) {c : ℝ}
    (hfair : ∀ a b, μ.prob (fun g => E g a b) = c) :
    (μ.product (P.product Q)).prob (selectedConflict E) =
      P.prob (fun a => a ≠ none) * Q.prob (fun b => b ≠ none) * c := by
  have hswap : (μ.product (P.product Q)).prob (selectedConflict E) =
      P.expect (fun a => Q.expect (fun b => μ.prob (fun g => selectedConflict E (g,a,b)))) := by
    simp only [prob, expect, product, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [hswap]
  have hnone (b : Option B) : μ.prob (fun g => selectedConflict E (g,none,b)) = 0 := by
    simp [selectedConflict]
  have hnone' (a : A) : μ.prob (fun g => selectedConflict E (g,some a,none)) = 0 := by
    simp [selectedConflict]
  simp only [expect, Fintype.sum_option, hnone, hnone', selectedConflict, hfair,
    prob_false, mul_zero, Finset.sum_const_zero, zero_add, ← Finset.mul_sum, ← Finset.sum_mul,
    P.occupied_mass, Q.occupied_mass]
  ring
end FiniteProb
theorem uniform_matrix_entry_fair {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    (FiniteProb.uniform (A × B → Bool)).prob (fun G => G (a,b) = true) = 1/2 := by
  have h := uniform_first_coordinate (Equiv.funSplitAt (a,b) Bool) true
  simpa using h
theorem zero_radius_conflict {A : Type*} [Fintype A] [DecidableEq A]
    (P : FiniteProb (Option A)) :
    ((FiniteProb.uniform (A × A → Bool)).product (P.product P)).prob
      (selectedConflict (fun G a b => G (a,b) = true)) =
        (P.prob (fun a => a ≠ none))^2 / 2 := by
  rw [FiniteProb.product_conflict_probability _ P P _ (fun a b => uniform_matrix_entry_fair a b)]
  ring
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
def pi {A : I → Type*} [DecidableEq I] [∀ i, Fintype (A i)]
    (P : ∀ i, FiniteProb (A i)) : FiniteProb (∀ i, A i) where
  weight x := ∏ i, (P i).weight (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (P i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum]
    simp only [(P _).total, Finset.prod_const_one]
theorem expect_pi_prod {A : I → Type*} [DecidableEq I] [∀ i, Fintype (A i)]
    (P : ∀ i, FiniteProb (A i)) (f : ∀ i, A i → ℝ) :
    (pi P).expect (fun x => ∏ i, f i (x i)) = ∏ i, (P i).expect (f i) := by
  simp only [expect, pi, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (P i).weight a * f i a)).symm
def Independent {A : I → Type*} (μ : FiniteProb Ω) (X : ∀ i, Ω → A i) : Prop :=
  ∀ f : ∀ i, A i → ℝ, μ.expect (fun ω => ∏ i, f i (X i ω)) =
    ∏ i, μ.expect (fun ω => f i (X i ω))
theorem pi_expect_coordinate {A : I → Type*} [DecidableEq I] [∀ i, Fintype (A i)]
    (P : ∀ i, FiniteProb (A i)) (i : I) (f : A i → ℝ) :
    (pi P).expect (fun x => f (x i)) = (P i).expect f := by
  classical
  let g : ∀ j, A j → ℝ := fun j => if h : j = i then fun a => f (h ▸ a) else fun _ => 1
  have hg (x : ∀ j, A j) : (∏ j, g j (x j)) = f (x i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro b _ hb
      simp [g, hb]
    · simp
  have he : (∏ j, (P j).expect (g j)) = (P i).expect f := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro b _ hb
      simp [g, hb]
    · simp
  rw [← he, ← expect_pi_prod P g]
  exact (pi P).expect_congr (fun x => (hg x).symm)
theorem pi_independent {A : I → Type*} [DecidableEq I] [∀ i, Fintype (A i)]
    (P : ∀ i, FiniteProb (A i)) : (pi P).Independent (fun i x => x i) := by
  intro f
  simp only [pi_expect_coordinate, expect_pi_prod]
theorem Independent.comp {A B : I → Type*} {μ : FiniteProb Ω}
    {X : ∀ i, Ω → A i} (h : μ.Independent X) (f : ∀ i, A i → B i) :
    μ.Independent (fun i ω => f i (X i ω)) := by
  intro g
  exact h (fun i a => g i (f i a))
def IndependentEvents (μ : FiniteProb Ω) (E : I → Ω → Prop) : Prop :=
  ∀ s : Finset I, μ.expect (fun ω => ∏ i ∈ s, bit (E i ω)) =
    ∏ i ∈ s, μ.prob (E i)
theorem Independent.events {A : I → Type*} {μ : FiniteProb Ω}
    {X : ∀ i, Ω → A i} (h : μ.Independent X) (E : ∀ i, A i → Prop) :
    μ.IndependentEvents (fun i ω => E i (X i ω)) := by
  intro s
  have hh := h (fun i a => if i ∈ s then bit (E i a) else 1)
  have hx (i : I) : μ.expect (fun ω => if i ∈ s then bit (E i (X i ω)) else 1) =
      if i ∈ s then μ.prob (fun ω => E i (X i ω)) else 1 := by
    by_cases hi : i ∈ s <;> simp [hi, prob]
  simpa only [hx, Finset.prod_ite_mem, Finset.inter_univ, Finset.univ_inter] using hh
theorem IndependentEvents.affine {μ : FiniteProb Ω} {E : I → Ω → Prop}
    (h : μ.IndependentEvents E) (c : I → ℝ) :
    μ.expect (fun ω => ∏ i, (1 + c i * bit (E i ω))) =
      ∏ i, (1 + c i * μ.prob (E i)) := by
  simp only [Finset.prod_one_add]
  rw [μ.expect_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.prod_mul_distrib, μ.expect_mul, h s]
def eventCount (E : I → Ω → Prop) (ω : Ω) : ℝ := ∑ i, bit (E i ω)
def eventMean (μ : FiniteProb Ω) (E : I → Ω → Prop) : ℝ := ∑ i, μ.prob (E i)
theorem eventMean_nonneg (μ : FiniteProb Ω) (E : I → Ω → Prop) :
    0 ≤ μ.eventMean E := Finset.sum_nonneg (fun i _ => μ.prob_nonneg (E i))
theorem expect_eventCount (μ : FiniteProb Ω) (E : I → Ω → Prop) :
    μ.expect (eventCount E) = μ.eventMean E := μ.expect_sum _ _
theorem IndependentEvents.exp_expect {μ : FiniteProb Ω} {E : I → Ω → Prop}
    (h : μ.IndependentEvents E) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * eventCount E ω)) =
      ∏ i, (1 + (Real.exp t - 1) * μ.prob (E i)) := by
  have he (ω : Ω) : Real.exp (t * eventCount E ω) =
      ∏ i, (1 + (Real.exp t - 1) * bit (E i ω)) := by
    simp only [eventCount, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : E i ω <;> simp [bit, hi]
  rw [μ.expect_congr he]
  exact h.affine _
theorem IndependentEvents.exp_expect_le {μ : FiniteProb Ω} {E : I → Ω → Prop}
    (h : μ.IndependentEvents E) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * eventCount E ω)) ≤
      Real.exp ((Real.exp t - 1) * μ.eventMean E) := by
  rw [h.exp_expect]
  calc
    _ ≤ ∏ i, Real.exp ((Real.exp t - 1) * μ.prob (E i)) := by
      apply Finset.prod_le_prod
      · intro i _
        have hp := μ.prob_nonneg (E i)
        have hp' := μ.prob_le_one (E i)
        nlinarith [mul_nonneg (Real.exp_pos t).le hp]
      · intro i _
        linarith [Real.add_one_le_exp ((Real.exp t - 1) * μ.prob (E i))]
    _ = _ := by rw [← Real.exp_sum]; simp [eventMean, Finset.mul_sum]
theorem prob_ge_le_expect_div (μ : FiniteProb Ω) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    μ.prob (fun ω => a ≤ f ω) ≤ μ.expect f / a := by
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm, prob, ← μ.expect_mul]
  exact μ.expect_mono (fun ω => by
    by_cases h : a ≤ f ω <;> simp [bit, h, hf ω, h])
theorem IndependentEvents.lower_tail {μ : FiniteProb Ω} {E : I → Ω → Prop}
    (h : μ.IndependentEvents E) :
    μ.prob (fun ω => eventCount E ω < 7 * μ.eventMean E / 8) ≤
      Real.exp (-μ.eventMean E / 128) := by
  have hnum : Real.exp (-(1:ℝ)/8) ≤ 113/128 := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := (1:ℝ)/8) (by norm_num)
    have hp := Real.exp_pos ((1:ℝ)/8)
    rw [show -(1:ℝ)/8 = -((1:ℝ)/8) by ring, Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hmono : μ.prob (fun ω => eventCount E ω < 7 * μ.eventMean E / 8) ≤
      μ.prob (fun ω => Real.exp (-(7 * μ.eventMean E / 8)/8) ≤
        Real.exp (-eventCount E ω/8)) := by
    apply μ.prob_mono
    intro ω hω
    exact Real.exp_le_exp.mpr (by linarith)
  have hm := μ.prob_ge_le_expect_div (fun ω => Real.exp (-eventCount E ω/8))
    (fun ω => (Real.exp_pos _).le) (Real.exp_pos (-(7 * μ.eventMean E / 8)/8))
  have he := h.exp_expect_le (-(1:ℝ)/8)
  have he' : μ.expect (fun ω => Real.exp (-eventCount E ω/8)) ≤
      Real.exp ((Real.exp (-(1:ℝ)/8)-1)*μ.eventMean E) := by
    convert he using 1
    congr 1
    funext ω
    congr 1
    ring
  calc
    _ ≤ _ := hmono.trans hm
    _ ≤ Real.exp ((Real.exp (-(1:ℝ)/8)-1)*μ.eventMean E) /
        Real.exp (-(7*μ.eventMean E/8)/8) :=
      div_le_div_of_nonneg_right he' (Real.exp_pos _).le
    _ = Real.exp (((Real.exp (-(1:ℝ)/8)-1)+7/64)*μ.eventMean E) := by
      rw [← Real.exp_sub]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hn := μ.eventMean_nonneg E
      nlinarith)
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [he] at h
  nlinarith
namespace FiniteProb
variable {Ω I A : Type*} [Fintype Ω] [Fintype I] [Fintype A]
theorem IndependentEvents.upper_tail_with_mean {μ : FiniteProb Ω}
    {E : I → Ω → Prop} (h : μ.IndependentEvents E) {a : ℝ} (ha : 1 ≤ a) :
    μ.prob (fun ω => a ≤ eventCount E ω) ≤
      4 * μ.eventMean E * Real.exp (2 * μ.eventMean E - a) := by
  have he1 : Real.exp 1 - 1 ≤ (2:ℝ) := by
    have he := Real.abs_exp_sub_one_le (x := (1:ℝ)) (by norm_num)
    exact (le_abs_self _).trans (by simpa using he)
  have hmean := μ.eventMean_nonneg E
  have he := (h.exp_expect_le 1).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right he1 hmean))
  simp only [one_mul] at he
  have h2 : (2:ℝ) ≤ Real.exp a := by
    have h1 := Real.add_one_le_exp (1:ℝ)
    have hm := Real.exp_le_exp.mpr ha
    linarith
  have hp : (Real.exp a / 2) * μ.prob (fun ω => a ≤ eventCount E ω) ≤
      μ.expect (fun ω => Real.exp (eventCount E ω) - 1) := by
    rw [prob, ← μ.expect_mul]
    apply μ.expect_mono
    intro ω
    have hn : 0 ≤ eventCount E ω := Finset.sum_nonneg (fun i _ => bit_nonneg (E i ω))
    by_cases hω : a ≤ eventCount E ω
    · simp only [bit, if_pos hω, mul_one]
      have hm := Real.exp_le_exp.mpr hω
      linarith
    · simp only [bit, if_neg hω, mul_zero]
      have hm := Real.exp_le_exp.mpr hn
      simpa using sub_nonneg.mpr hm
  rw [μ.expect_sub, μ.expect_const] at hp
  have hp' : μ.prob (fun ω => a ≤ eventCount E ω) ≤
      4 * μ.eventMean E * Real.exp (2 * μ.eventMean E) / Real.exp a := by
    apply (le_div_iff₀ (Real.exp_pos a)).mpr
    nlinarith [exp_sub_one_le_mul_exp (2 * μ.eventMean E)]
  simpa only [Real.exp_sub, mul_div_assoc] using hp'
def labelWeight (μ : FiniteProb Ω) (L : I → Ω → Finset A) (a : A) : ℝ :=
  μ.eventMean (fun i ω => a ∈ L i ω)
def totalListWeight (μ : FiniteProb Ω) (L : I → Ω → Finset A) : ℝ :=
  ∑ a, μ.labelWeight L a
theorem totalListWeight_eq (μ : FiniteProb Ω) (L : I → Ω → Finset A) :
    μ.totalListWeight L = ∑ i, μ.expect (fun ω => ((L i ω).card : ℝ)) := by
  unfold totalListWeight labelWeight eventMean prob
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← μ.expect_sum]
  apply μ.expect_congr
  intro ω
  classical
  have hs := Finset.sum_subset (f := fun x => bit (x ∈ L i ω))
    (Finset.subset_univ (L i ω)) (fun x _ hx => by simp [bit, hx])
  rw [← hs]
  calc
    _ = ∑ _x ∈ L i ω, (1:ℝ) :=
      Finset.sum_congr rfl (fun x hx => by simp [bit, hx])
    _ = _ := by simp
theorem frequent_label_bound (μ : FiniteProb Ω) (L : I → Ω → Finset A)
    (hind : μ.Independent L) {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 1 ≤ a) :
    μ.prob (fun ω => ∃ b, b ∉ bestList (μ.labelWeight L) M ∧
      a ≤ eventCount (fun i ω => b ∈ L i ω) ω) ≤
      4 * μ.totalListWeight L * Real.exp (2 * μ.totalListWeight L / M - a) := by
  let C := μ.totalListWeight L
  let B := bestList (μ.labelWeight L) M
  have hw (b : A) : 0 ≤ μ.labelWeight L b := μ.eventMean_nonneg _
  have hout (b : A) (hb : b ∉ B) : μ.labelWeight L b ≤ C / M :=
    bestList_outside_le _ M hM hw hb
  have hbnd (b : A) : μ.prob (fun ω => b ∉ B ∧
      a ≤ eventCount (fun i ω => b ∈ L i ω) ω) ≤
      4 * μ.labelWeight L b * Real.exp (2*C/M-a) := by
    by_cases hb : b ∈ B
    · simp only [hb, not_true_eq_false, false_and, prob_false]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw b)) (Real.exp_pos _).le
    · simp only [hb, not_false_eq_true, true_and]
      have he := (hind.events (fun _ S => b ∈ S)).upper_tail_with_mean ha
      apply he.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (hw b))
      apply Real.exp_le_exp.mpr
      have hh := hout b hb
      change μ.eventMean (fun i ω => b ∈ L i ω) ≤ C / M at hh
      nlinarith only [hh, show 2*C/(M:ℝ) = 2*(C/M) by ring]
  calc
    _ ≤ ∑ b, μ.prob (fun ω => b ∉ B ∧ a ≤ eventCount (fun i ω => b ∈ L i ω) ω) :=
      μ.prob_exists_le_sum _
    _ ≤ ∑ b, 4 * μ.labelWeight L b * Real.exp (2*C/M-a) :=
      Finset.sum_le_sum (fun b _ => hbnd b)
    _ = _ := by simp [totalListWeight, C, ← Finset.sum_mul, ← Finset.mul_sum]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω I A B : Type*} [Fintype Ω] [Fintype I] [Fintype A] [Fintype B]
theorem prob_indexed_conditioning (μ : FiniteProb Ω) (X : Ω → B)
    (E : B → Ω → Prop) :
    (∑ b, (μ.map X).weight b * (μ.given X b).prob (E b)) =
      μ.prob (fun ω => E (X ω) ω) := by
  simp only [prob, μ.weighted_given_expect]
  rw [← μ.expect_sum]
  apply μ.expect_congr
  intro ω
  rw [Finset.sum_eq_single (X ω)]
  · simp [bit]
  · intro b _ hb
    simp [bit, Ne.symm hb]
  · simp
theorem listTail_prob (P : FiniteProb (Option A)) (S : Finset A) :
    P.listTail S = P.prob (fun x => ∃ a, x = some a ∧ a ∉ S) := by
  simp only [listTail, prob, expect, Fintype.sum_option]
  rw [show bit (∃ a, (none : Option A) = some a ∧ a ∉ S) = 0 by simp [bit], mul_zero, zero_add]
  have he (b : A) : bit (∃ a, some b = some a ∧ a ∉ S) = bit (b ∉ S) := by
    congr 1
    simp
  simp only [he]
  calc
    _ = ∑ a ∈ Finset.univ \ S, P.weight (some a) * bit (a ∉ S) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [bit, (Finset.mem_sdiff.mp ha).2]
    _ = _ := Finset.sum_subset Finset.sdiff_subset (fun a _ ha => by
      have hm : a ∈ S := by simpa using ha
      simp [bit, hm])
omit [Fintype Ω] in
theorem eventCount_partition (E C : I → Ω → Prop) (ω : Ω) :
    eventCount E ω = eventCount (fun i ω => E i ω ∧ C i ω) ω +
      eventCount (fun i ω => E i ω ∧ ¬ C i ω) ω := by
  rw [eventCount, eventCount, eventCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hE : E i ω <;> by_cases hC : C i ω <;> simp [bit, hE, hC]
theorem many_eligible_captures (μ : FiniteProb Ω) (E C : I → Ω → Prop)
    (hind : μ.IndependentEvents E) {t : ℝ}
    (hmiss : ∀ i, μ.prob (fun ω => E i ω ∧ ¬ C i ω) ≤ t/2 * μ.prob (E i))
    (hsmall : Real.exp (-μ.eventMean E / 128) ≤ t/12)
    (hmean : 0 < μ.eventMean E) :
    μ.prob (fun ω => eventCount (fun i ω => E i ω ∧ C i ω) ω < μ.eventMean E/8) ≤
      3*t/4 := by
  let U := eventCount (fun i ω => E i ω ∧ ¬ C i ω)
  have hEU : μ.expect U ≤ t/2 * μ.eventMean E := by
    rw [show μ.expect U = ∑ i, μ.prob (fun ω => E i ω ∧ ¬ C i ω) from μ.expect_eventCount _]
    calc
      _ ≤ ∑ i, t/2 * μ.prob (E i) := Finset.sum_le_sum (fun i _ => hmiss i)
      _ = _ := by rw [← Finset.mul_sum]; rfl
  have hbad := μ.prob_mono (p := fun ω =>
    eventCount (fun i ω => E i ω ∧ C i ω) ω < μ.eventMean E/8)
    (q := fun ω => eventCount E ω < 7*μ.eventMean E/8 ∨ 3*μ.eventMean E/4 ≤ U ω) (by
      intro ω hω
      by_cases hL : eventCount E ω < 7*μ.eventMean E/8
      · exact Or.inl hL
      · right
        have heq := eventCount_partition E C ω
        change eventCount E ω = _ + U ω at heq
        linarith)
  have hMarkov := μ.prob_ge_le_expect_div U
    (fun ω => Finset.sum_nonneg (fun i _ => bit_nonneg (E i ω ∧ ¬ C i ω)))
    (show 0 < 3*μ.eventMean E/4 by linarith)
  have hquot : μ.expect U / (3*μ.eventMean E/4) ≤ 2*t/3 := by
    apply (div_le_iff₀ (show 0 < 3*μ.eventMean E/4 by linarith)).mpr
    nlinarith
  have hunion := μ.prob_or_le (fun ω => eventCount E ω < 7*μ.eventMean E/8)
    (fun ω => 3*μ.eventMean E/4 ≤ U ω)
  have hlow := hind.lower_tail
  linarith
def listCaptures (Z : Ω → Option A) (L : Ω → Finset A) (ω : Ω) : Prop :=
  Z ω = none ∨ ∃ a, Z ω = some a ∧ a ∈ L ω
theorem fixed_list_from_many_captures (μ : FiniteProb Ω) (Z : Ω → Option A)
    (L : I → Ω → Finset A) (E : I → Ω → Prop) (B : Finset A) (a : ℝ)
    {u v : ℝ}
    (hcapture : μ.prob (fun ω => eventCount (fun i ω => E i ω ∧ listCaptures Z (L i) ω) ω < a) ≤ u)
    (hfrequent : μ.prob (fun ω => ∃ b, b ∉ B ∧ a ≤ eventCount (fun i ω => b ∈ L i ω) ω) ≤ v) :
    (μ.map Z).listTail B ≤ u + v := by
  rw [listTail_prob, μ.prob_map]
  have hsub := μ.prob_mono (p := fun ω => ∃ b, Z ω = some b ∧ b ∉ B)
    (q := fun ω => eventCount (fun i ω => E i ω ∧ listCaptures Z (L i) ω) ω < a ∨
      ∃ b, b ∉ B ∧ a ≤ eventCount (fun i ω => b ∈ L i ω) ω) (by
      intro ω hω
      obtain ⟨b, hZ, hb⟩ := hω
      by_cases hc : eventCount (fun i ω => E i ω ∧ listCaptures Z (L i) ω) ω < a
      · exact Or.inl hc
      · right
        refine ⟨b, hb, (le_of_not_gt hc).trans ?_⟩
        apply Finset.sum_le_sum
        intro i _
        apply bit_mono
        intro hi
        rcases hi.2 with hnone | ⟨b', hb', hmem⟩
        · simp [hZ] at hnone
        · have he : b = b' := Option.some.inj (hZ.symm.trans hb')
          exact he ▸ hmem)
  have hu := μ.prob_or_le
    (fun ω => eventCount (fun i ω => E i ω ∧ listCaptures Z (L i) ω) ω < a)
    (fun ω => ∃ b, b ∉ B ∧ a ≤ eventCount (fun i ω => b ∈ L i ω) ω)
  linarith
end FiniteProb
end
end MISLocal
end
section
namespace MISLocal
noncomputable section
theorem exp_neg_nat_log {D : ℝ} (hD : 0 < D) (n : ℕ) :
    Real.exp (-(n : ℝ) * Real.log D) = 1 / D^n := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hD, one_div]
theorem branch_parameter_estimates {D ell M C ν t : ℝ}
    (hD : 12 ≤ D) (hlog : 1 ≤ Real.log D) (hM : 0 < M)
    (hellM : 32*ell ≤ M) (hC0 : 0 ≤ C) (hC : C ≤ ell*ν)
    (hCmax : C ≤ D^4) (hν : 256*Real.log D ≤ ν) (ht : 1/D ≤ t) :
    1 ≤ ν/8 ∧ Real.exp (-ν/128) ≤ t/12 ∧
      4*C*Real.exp (2*C/M-ν/8) ≤ t/8 := by
  have hDp : 0 < D := by linarith
  have hν0 : 0 ≤ ν := by linarith
  have hsmall : Real.exp (-ν/128) ≤ 1/D^2 := by
    calc
      _ ≤ Real.exp (-(2:ℝ)*Real.log D) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := exp_neg_nat_log hDp 2
  have hDsmall : (1:ℝ)/D^2 ≤ (1/D)/12 := by
    calc
      _ ≤ 1/(12*D) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = _ := by ring
  have hCM : 2*C/M ≤ ν/16 := by
    apply (div_le_iff₀ hM).mpr
    nlinarith [mul_le_mul_of_nonneg_right hellM hν0]
  have hexp : Real.exp (2*C/M-ν/8) ≤ 1/D^16 := by
    calc
      _ ≤ Real.exp (-(16:ℝ)*Real.log D) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := exp_neg_nat_log hDp 16
  have hpow : (32:ℝ) ≤ D^11 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ D by linarith) 11
    norm_num at h
    linarith
  have hlarge : 4*D^4/D^16 ≤ 1/(8*D) := by
    apply (div_le_div_iff₀ (pow_pos hDp 16) (by positivity : 0 < 8*D)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hpow (pow_nonneg hDp.le 5)]
  refine ⟨by linarith, hsmall.trans (hDsmall.trans (by linarith)), ?_⟩
  calc
    _ ≤ 4*C*(1/D^16) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 4*D^4/D^16 := by
      simpa [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCmax (by norm_num : (0:ℝ) ≤ 4))
          (inv_nonneg.mpr (pow_nonneg hDp.le 16))
    _ ≤ 1/(8*D) := hlarge
    _ ≤ t/8 := by rw [show (1:ℝ)/(8*D) = (1/D)/8 by ring]; linarith
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω I A B : Type*} [Fintype Ω] [Fintype I] [Fintype A] [Fintype B]
def branchEligible (μ : FiniteProb Ω) (X : I → Ω → B) (Z : Ω → Option A)
    (ell : ℕ) (t : ℝ) (i : I) (b : B) : Prop :=
  ((μ.given (X i) b).map Z).tail ell < t/2
def branchList (μ : FiniteProb Ω) (X : I → Ω → B) (Z : Ω → Option A)
    (ell : ℕ) (t : ℝ) (i : I) (b : B) : Finset A :=
  if μ.branchEligible X Z ell t i b then ((μ.given (X i) b).map Z).outputList ell else ∅
omit [Fintype Ω] [Fintype A] in
theorem not_listCaptures_iff (Z : Ω → Option A) (L : Ω → Finset A) (ω : Ω) :
    ¬ listCaptures Z L ω ↔ ∃ a, Z ω = some a ∧ a ∉ L ω := by
  cases h : Z ω <;> simp [listCaptures, h]
omit [Fintype I] in
theorem branch_miss_probability (μ : FiniteProb Ω) (X : I → Ω → B)
    (Z : Ω → Option A) (ell : ℕ) (t : ℝ) (i : I) :
    μ.prob (fun ω => μ.branchEligible X Z ell t i (X i ω) ∧
      ¬ listCaptures Z (fun ω => μ.branchList X Z ell t i (X i ω)) ω) ≤
      t/2 * μ.prob (fun ω => μ.branchEligible X Z ell t i (X i ω)) := by
  let eligible := μ.branchEligible X Z ell t i
  let lists := μ.branchList X Z ell t i
  have hind : μ.prob (fun ω => eligible (X i ω) ∧
      ∃ a, Z ω = some a ∧ a ∉ lists (X i ω)) =
      ∑ b, (μ.map (X i)).weight b * (μ.given (X i) b).prob
        (fun ω => eligible b ∧ ∃ a, Z ω = some a ∧ a ∉ lists b) :=
    (μ.prob_indexed_conditioning (X i)
      (fun b ω => eligible b ∧ ∃ a, Z ω = some a ∧ a ∉ lists b)).symm
  simp_rw [not_listCaptures_iff]
  change μ.prob (fun ω => eligible (X i ω) ∧ ∃ a, Z ω = some a ∧ a ∉ lists (X i ω)) ≤ _
  rw [hind]
  have hpoint (b : B) : (μ.given (X i) b).prob
      (fun ω => eligible b ∧ ∃ a, Z ω = some a ∧ a ∉ lists b) ≤ t/2 * bit (eligible b) := by
    by_cases hb : eligible b
    · simp only [hb, true_and, bit, if_true, mul_one]
      have hl : lists b = ((μ.given (X i) b).map Z).outputList ell := by
        simp only [lists, branchList, show μ.branchEligible X Z ell t i b from hb, if_true]
      rw [hl, ← (μ.given (X i) b).prob_map Z
        (fun z => ∃ a, z = some a ∧ a ∉ ((μ.given (X i) b).map Z).outputList ell),
        ← listTail_prob]
      exact le_of_lt hb
    · simp [hb, bit]
  calc
    _ ≤ ∑ b, (μ.map (X i)).weight b * (t/2 * bit (eligible b)) :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hpoint b) ((μ.map (X i)).nonneg b))
    _ = _ := by
      change (μ.map (X i)).expect (fun b => t/2 * bit (eligible b)) = _
      rw [expect_mul, ← prob, prob_map]
theorem branchList_total_weight (μ : FiniteProb Ω) (X : I → Ω → B)
    (Z : Ω → Option A) (ell : ℕ) (t : ℝ) :
    μ.totalListWeight (fun i ω => μ.branchList X Z ell t i (X i ω)) ≤
      (ell : ℝ) * μ.eventMean (fun i ω => μ.branchEligible X Z ell t i (X i ω)) := by
  rw [μ.totalListWeight_eq]
  have hcard (i : I) (ω : Ω) :
      ((μ.branchList X Z ell t i (X i ω)).card : ℝ) ≤
        (ell : ℝ) * bit (μ.branchEligible X Z ell t i (X i ω)) := by
    by_cases h : μ.branchEligible X Z ell t i (X i ω)
    · simp only [branchList, h, if_true, bit, mul_one]
      exact_mod_cast bestList_card (fun a => ((μ.given (X i) (X i ω)).map Z).weight (some a)) ell
    · simp [branchList, h, bit]
  calc
    _ ≤ ∑ i, μ.expect (fun ω => (ell : ℝ) * bit (μ.branchEligible X Z ell t i (X i ω))) :=
      Finset.sum_le_sum (fun i _ => μ.expect_mono (hcard i))
    _ = _ := by simp only [μ.expect_mul, ← Finset.mul_sum, eventMean, prob]
theorem branch_transfer (μ : FiniteProb Ω) (X : I → Ω → B) (Z : Ω → Option A)
    (hind : μ.Independent X) (ell M : ℕ)
    (hD : 12 ≤ (Fintype.card I : ℝ)) (hlog : 1 ≤ Real.log (Fintype.card I : ℝ))
    (hM : 0 < M) (hellM : 32 * ell ≤ M)
    (hsize : (M : ℝ) * Fintype.card I ≤ (Fintype.card I : ℝ)^4)
    (ht : 1/(Fintype.card I : ℝ) ≤ (μ.map Z).tail M) :
    (∑ i, μ.prob (fun ω => ((μ.given (X i) (X i ω)).map Z).tail ell < (μ.map Z).tail M/2)) ≤
      256 * Real.log (Fintype.card I : ℝ) := by
  let D : ℝ := Fintype.card I
  let t := (μ.map Z).tail M
  let E : I → Ω → Prop := fun i ω => μ.branchEligible X Z ell t i (X i ω)
  let L : I → Ω → Finset A := fun i ω => μ.branchList X Z ell t i (X i ω)
  let ν := μ.eventMean E
  let C := μ.totalListWeight L
  let S := bestList (μ.labelWeight L) M
  change ν ≤ 256*Real.log D
  by_contra h
  have hν : 256*Real.log D ≤ ν := (lt_of_not_ge h).le
  have hν0 : (0:ℝ) < ν := by dsimp [D] at hν; linarith
  have hDp : 0 < D := by dsimp [D]; linarith
  have ht0 : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hDp) ht
  have hνD : ν ≤ D := by
    calc
      _ ≤ ∑ _i : I, (1:ℝ) := Finset.sum_le_sum (fun i _ => μ.prob_le_one (E i))
      _ = _ := by simp [D]
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun a _ => μ.eventMean_nonneg (fun i ω => a ∈ L i ω))
  have hC : C ≤ (ell:ℝ)*ν := μ.branchList_total_weight X Z ell t
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hellM' : (32:ℝ)*ell ≤ M := by exact_mod_cast hellM
  have hellM'' : (ell:ℝ) ≤ M := by nlinarith [show (0:ℝ) ≤ ell by positivity]
  have hCmax : C ≤ D^4 := by
    have hc1 := mul_le_mul_of_nonneg_left hνD (Nat.cast_nonneg ell)
    have hc2 := mul_le_mul_of_nonneg_right hellM'' hDp.le
    change (M:ℝ)*D ≤ D^4 at hsize
    linarith
  obtain ⟨ha, hsmall, hfreq⟩ := branch_parameter_estimates hD hlog hM' hellM' hC0 hC hCmax hν ht
  have hcap := μ.many_eligible_captures E (fun i => listCaptures Z (L i))
    (hind.events (μ.branchEligible X Z ell t))
    (fun i => μ.branch_miss_probability X Z ell t i) hsmall hν0
  have hfrequent := (μ.frequent_label_bound L (hind.comp (μ.branchList X Z ell t)) hM ha).trans hfreq
  have hfixed := μ.fixed_list_from_many_captures Z L E S (ν/8) hcap hfrequent
  have htail : t ≤ (μ.map Z).listTail S := (μ.map Z).tail_minimal M S (bestList_card _ _)
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {A B : Type*} [Fintype A] [Fintype B]
theorem weighted_tail_lower (P : FiniteProb (Option A)) (v : A → ℝ)
    (hv : ∀ a, 0 ≤ v a) {ell : ℕ} (hell : 0 < ell) {c : ℝ} (hc : 0 ≤ c)
    (hsets : ∀ S : Finset A, S.card = ell → (ell : ℝ) * c ≤ ∑ a ∈ S, v a) :
    P.tail ell * c ≤ ∑ a, P.weight (some a) * v a := by
  let bad : Finset A := Finset.univ.filter (fun a => v a < c)
  have hbad : bad.card < ell := by
    by_contra h
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt h)
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun a ha =>
      (Finset.mem_filter.mp (hS ha)).2)
    have hs := hsets S hcard
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hlt
    exact not_lt_of_ge hs hlt
  have hgood {a : A} (ha : a ∈ Finset.univ \ bad) : c ≤ v a := by
    have hn := (Finset.mem_sdiff.mp ha).2
    simpa [bad, not_lt] using hn
  calc
    _ ≤ P.listTail bad * c := mul_le_mul_of_nonneg_right (P.tail_minimal ell bad hbad.le) hc
    _ = ∑ a ∈ Finset.univ \ bad, P.weight (some a) * c := by
      simp only [listTail, Finset.sum_mul]
    _ ≤ ∑ a ∈ Finset.univ \ bad, P.weight (some a) * v a := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hgood ha) (P.nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      (fun a _ _ => mul_nonneg (P.nonneg _) (hv a))
theorem dense_rectangle_tail_product (P : FiniteProb (Option A))
    (Q : FiniteProb (Option B)) (G : A → B → ℝ)
    (hG : ∀ a b, 0 ≤ G a b) {ell : ℕ} (hell : 0 < ell)
    {rho : ℝ} (hrho : 0 ≤ rho)
    (hdense : ∀ S : Finset A, S.card = ell → ∀ T : Finset B, T.card = ell →
      rho * (ell : ℝ)^2 ≤ ∑ a ∈ S, ∑ b ∈ T, G a b) :
    rho * P.tail ell * Q.tail ell ≤
      ∑ a, ∑ b, P.weight (some a) * Q.weight (some b) * G a b := by
  have ht := Q.listTail_nonneg (Q.outputList ell)
  change 0 ≤ Q.tail ell at ht
  have h := P.weighted_tail_lower (fun a => ∑ b, Q.weight (some b) * G a b)
    (fun a => Finset.sum_nonneg (fun b _ => mul_nonneg (Q.nonneg _) (hG a b)))
    hell (c := rho * Q.tail ell) (mul_nonneg hrho ht) (by
      intro S hS
      have hinner := Q.weighted_tail_lower (fun b => ∑ a ∈ S, G a b)
        (fun b => Finset.sum_nonneg (fun a _ => hG a b)) hell
        (c := rho * ell) (mul_nonneg hrho (Nat.cast_nonneg _)) (by
          intro T hT
          have hrect := hdense S hS T hT
          rw [Finset.sum_comm] at hrect
          nlinarith)
      simp only [Finset.mul_sum] at hinner
      rw [Finset.sum_comm] at hinner
      nlinarith)
  simpa only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h
theorem dense_boolean_tail_product (P : FiniteProb (Option A))
    (Q : FiniteProb (Option B)) (G : A → B → Prop)
    {ell : ℕ} (hell : 0 < ell)
    (hdense : ∀ S : Finset A, S.card = ell → ∀ T : Finset B, T.card = ell →
      (ell : ℝ)^2 / 4 ≤ ∑ a ∈ S, ∑ b ∈ T, bit (G a b)) :
    P.tail ell * Q.tail ell ≤
      4 * ∑ a, ∑ b, P.weight (some a) * Q.weight (some b) * bit (G a b) := by
  have h := P.dense_rectangle_tail_product Q (fun a b => bit (G a b))
    (fun a b => bit_nonneg _) hell (rho := 1/4) (by norm_num)
    (by intro S hS T hT; convert hdense S hS T hT using 1; ring)
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def restrictOutput {A : Type*} (P : A → Prop) (x : Option A) : Option A :=
  match x with
  | none => none
  | some a => if P a then some a else none
theorem restrictOutput_eq_some {A : Type*} (P : A → Prop) (x : Option A) (a : A) :
    restrictOutput P x = some a ↔ x = some a ∧ P a := by
  cases x with
  | none => simp [restrictOutput]
  | some b =>
    by_cases hba : b = a
    · subst b
      by_cases ha : P a <;> simp [restrictOutput, ha]
    · by_cases hb : P b <;> simp [restrictOutput, hb, hba]
theorem restrictOutput_partition {A : Type*} (P : A → Prop) (x : Option A) :
    bit (restrictOutput P x ≠ none) + bit (restrictOutput (fun a => ¬P a) x ≠ none) =
      bit (x ≠ none) := by
  cases x with
  | none => simp [restrictOutput, bit]
  | some a => by_cases h : P a <;> simp [restrictOutput, bit, h]
theorem restricted_conflicts {A B : Type*} (E : A → B → Prop)
    (P : A → Prop) (Q : B → Prop) (x : Option A) (y : Option B) :
    bit (selectedConflict (fun _ : Unit => E) ((), restrictOutput P x, restrictOutput Q y)) +
      bit (selectedConflict (fun _ : Unit => E)
        ((), restrictOutput (fun a => ¬ P a) x, restrictOutput (fun b => ¬ Q b) y)) ≤
      bit (selectedConflict (fun _ : Unit => E) ((),x,y)) := by
  cases x with
  | none => simp [restrictOutput, selectedConflict, bit]
  | some a =>
    cases y with
    | none => simp [restrictOutput, selectedConflict, bit]
    | some b =>
      by_cases hp : P a <;> by_cases hq : Q b <;> by_cases he : E a b <;>
        simp [restrictOutput, selectedConflict, bit, hp, hq, he]
namespace FiniteProb
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
theorem given_support_eq (μ : FiniteProb Ω) (Y : Ω → B) (b : B)
    (hb : 0 < (μ.map Y).weight b) {ω : Ω} (hω : 0 < (μ.given Y b).weight ω) :
    Y ω = b := by
  by_contra h
  rw [given_weight μ Y b hb] at hω
  simp [bit, h] at hω
theorem given_prob_congr (μ : FiniteProb Ω) (Y : Ω → B) (b : B)
    (hb : 0 < (μ.map Y).weight b) (E F : Ω → Prop)
    (h : ∀ ω, Y ω = b → (E ω ↔ F ω)) :
    (μ.given Y b).prob E = (μ.given Y b).prob F := by
  apply (μ.given Y b).expect_congr_on_support
  intro ω hω
  exact congrArg bit (propext (h ω (μ.given_support_eq Y b hb hω)))
def keptOutput (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B) (m : ℕ) (ω : Ω) : Option A :=
  restrictOutput (fun a => a ∈ ((μ.given Y (Y ω)).map Z).outputList m) (Z ω)
def deletedOutput (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B) (m : ℕ) (ω : Ω) : Option A :=
  restrictOutput (fun a => a ∉ ((μ.given Y (Y ω)).map Z).outputList m) (Z ω)
theorem kept_deleted_mass (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B) (m : ℕ) :
    μ.prob (fun ω => μ.keptOutput Z Y m ω ≠ none) +
      μ.prob (fun ω => μ.deletedOutput Z Y m ω ≠ none) = μ.prob (fun ω => Z ω ≠ none) := by
  rw [prob, prob, ← μ.expect_add]
  exact μ.expect_congr (fun ω => restrictOutput_partition _ (Z ω))
theorem deleted_given_atom (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B)
    (m : ℕ) (b : B) (hb : 0 < (μ.map Y).weight b) (a : A) :
    ((μ.given Y b).map (μ.deletedOutput Z Y m)).weight (some a) =
      if a ∈ ((μ.given Y b).map Z).outputList m then 0 else ((μ.given Y b).map Z).weight (some a) := by
  change (μ.given Y b).prob (fun ω => μ.deletedOutput Z Y m ω = some a) = _
  rw [μ.given_prob_congr Y b hb _ (fun ω => Z ω = some a ∧ a ∉ ((μ.given Y b).map Z).outputList m)
    (by intro ω hω; simp only [deletedOutput, hω, restrictOutput_eq_some])]
  by_cases ha : a ∈ ((μ.given Y b).map Z).outputList m
  · simp only [ha, not_true_eq_false, and_false, if_true, prob_false]
  · simp only [ha, not_false_eq_true, and_true, if_false]
    rfl
theorem deleted_given_atom_le (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B)
    {m : ℕ} (hm : 0 < m) (b : B) (hb : 0 < (μ.map Y).weight b) (a : A) :
    ((μ.given Y b).map (μ.deletedOutput Z Y m)).weight (some a) ≤ 1/(m : ℝ) := by
  rw [μ.deleted_given_atom Z Y m b hb a]
  by_cases ha : a ∈ ((μ.given Y b).map Z).outputList m
  · simp only [ha, if_true]; positivity
  · simp only [ha, if_false]
    exact outside_outputList_le _ m hm ha
theorem kept_given_support (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B)
    (m : ℕ) (b : B) (hb : 0 < (μ.map Y).weight b) (a : A)
    (ha : a ∉ ((μ.given Y b).map Z).outputList m) :
    ((μ.given Y b).map (μ.keptOutput Z Y m)).weight (some a) = 0 := by
  change (μ.given Y b).prob (fun ω => μ.keptOutput Z Y m ω = some a) = _
  rw [μ.given_prob_congr Y b hb _ (fun _ => False) (by
    intro ω hω
    simp only [keptOutput, hω, restrictOutput_eq_some, ha, and_false])]
  exact prob_false _
theorem tail_lower_of_atom_bound (P : FiniteProb (Option A)) (M : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hatom : ∀ a, P.weight (some a) ≤ c) :
    P.prob (fun a => a ≠ none) - (M : ℝ)*c ≤ P.tail M := by
  change _ ≤ P.listTail (P.outputList M)
  rw [P.listTail_eq]
  have hs := Finset.sum_le_sum (s := P.outputList M) (fun a _ => hatom a)
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : ((P.outputList M).card : ℝ) ≤ M := by exact_mod_cast bestList_card _ M
  have hm := mul_le_mul_of_nonneg_right hcard hc
  linarith
theorem deleted_given_tail_lower (μ : FiniteProb Ω) (Z : Ω → Option A) (Y : Ω → B)
    {m : ℕ} (hm : 0 < m) (M : ℕ) (b : B) (hb : 0 < (μ.map Y).weight b) :
    (μ.given Y b).prob (fun ω => μ.deletedOutput Z Y m ω ≠ none) - (M : ℝ)/m ≤
      ((μ.given Y b).map (μ.deletedOutput Z Y m)).tail M := by
  have h := (((μ.given Y b).map (μ.deletedOutput Z Y m))).tail_lower_of_atom_bound M
    (show 0 ≤ (1:ℝ)/m by positivity) (μ.deleted_given_atom_le Z Y hm b hb)
  simpa [prob_map, div_eq_mul_inv] using h
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem hellinger_term_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p*(Real.log p - Real.log q) - p + q := by
  have hg := gibbs_term (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)
    (fun h => Real.sqrt_pos.mpr (hs (Real.sqrt_pos.mp h)))
  rw [Real.log_sqrt hp, Real.log_sqrt hq] at hg
  have hm := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg p)
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt hp] at hm
  have hsp := Real.sq_sqrt hp
  have hsq := Real.sq_sqrt hq
  nlinarith
namespace FiniteProb
variable {Ω : Type*} [Fintype Ω]
theorem prob_eq_sum_filter (μ : FiniteProb Ω) (E : Ω → Prop) :
    μ.prob E = ∑ ω ∈ Finset.univ.filter E, μ.weight ω := by
  simp [prob, expect, bit, Finset.sum_filter]
def hellingerSq (P Q : FiniteProb Ω) : ℝ :=
  ∑ ω, (Real.sqrt (P.weight ω) - Real.sqrt (Q.weight ω))^2
theorem hellingerSq_le_kl (P Q : FiniteProb Ω) (h : P.Dominated Q) :
    P.hellingerSq Q ≤ P.kl Q := by
  have hs := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) =>
    hellinger_term_le (P.nonneg ω) (Q.nonneg ω) (h ω))
  simpa [hellingerSq, kl, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    P.total, Q.total] using hs
theorem sqrt_event_sq_le_hellingerSq (P Q : FiniteProb Ω) (E : Ω → Prop) :
    (Real.sqrt (P.prob E) - Real.sqrt (Q.prob E))^2 ≤ P.hellingerSq Q := by
  let s := Finset.univ.filter E
  have hp : P.prob E = ∑ ω ∈ s, P.weight ω := P.prob_eq_sum_filter E
  have hq : Q.prob E = ∑ ω ∈ s, Q.weight ω := Q.prob_eq_sum_filter E
  have hcs := Real.sum_sqrt_mul_sqrt_le s P.nonneg Q.nonneg
  rw [← hp, ← hq] at hcs
  have heq : (∑ ω ∈ s, (Real.sqrt (P.weight ω)-Real.sqrt (Q.weight ω))^2) =
      P.prob E + Q.prob E - 2*(∑ ω ∈ s, Real.sqrt (P.weight ω)*Real.sqrt (Q.weight ω)) := by
    simp only [sub_sq, Real.sq_sqrt (P.nonneg _), Real.sq_sqrt (Q.nonneg _),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      ← hp, ← hq]
    ring
  have hsub : (∑ ω ∈ s, (Real.sqrt (P.weight ω)-Real.sqrt (Q.weight ω))^2) ≤
      P.hellingerSq Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ω _ _ => sq_nonneg _)
  rw [heq] at hsub
  nlinarith [Real.sq_sqrt (P.prob_nonneg E), Real.sq_sqrt (Q.prob_nonneg E)]
theorem sqrt_event_sq_le_kl (P Q : FiniteProb Ω) (h : P.Dominated Q) (E : Ω → Prop) :
    (Real.sqrt (P.prob E) - Real.sqrt (Q.prob E))^2 ≤ P.kl Q :=
  (P.sqrt_event_sq_le_hellingerSq Q E).trans (P.hellingerSq_le_kl Q h)
theorem sqrt_event_le (P Q : FiniteProb Ω) (h : P.Dominated Q) (E : Ω → Prop) :
    Real.sqrt (Q.prob E) ≤ Real.sqrt (P.prob E) + Real.sqrt (P.kl Q) := by
  have hs := P.sqrt_event_sq_le_kl Q h E
  have hk := Real.sq_sqrt (P.kl_nonneg Q h)
  nlinarith [Real.sqrt_nonneg (P.prob E), Real.sqrt_nonneg (Q.prob E),
    Real.sqrt_nonneg (P.kl Q)]
theorem event_le_two_mul_add_kl (P Q : FiniteProb Ω) (h : P.Dominated Q) (E : Ω → Prop) :
    Q.prob E ≤ 2*P.prob E + 2*P.kl Q := by
  have hs := P.sqrt_event_sq_le_kl Q h E
  have hp := Real.sq_sqrt (P.prob_nonneg E)
  have hq := Real.sq_sqrt (Q.prob_nonneg E)
  nlinarith [sq_nonneg (2*Real.sqrt (P.prob E) - Real.sqrt (Q.prob E))]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C T : Type*}
  [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype T]
@[ext] theorem ext {P Q : FiniteProb Ω} (h : ∀ ω, P.weight ω = Q.weight ω) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h
@[simp] theorem map_id (μ : FiniteProb Ω) : μ.map id = μ := by
  ext ω
  simp [map, prob, expect, bit]
theorem map_comp (μ : FiniteProb Ω) (X : Ω → A) (f : A → B) :
    (μ.map X).map f = μ.map (fun ω => f (X ω)) := by
  ext b
  exact μ.prob_map X _
theorem entropyOf_same_fibers (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B)
    (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') : μ.entropyOf X = μ.entropyOf Y := by
  rw [entropyOf_eq_expect, entropyOf_eq_expect]
  apply μ.expect_congr
  intro ω
  exact congrArg (fun p : ℝ => -Real.log p) (μ.prob_congr (fun ω' => h ω' ω))
theorem entropyOf_determined_le (μ : FiniteProb Ω) (Y : Ω → B) (f : B → A) :
    μ.entropyOf (fun ω => f (Y ω)) ≤ μ.entropyOf Y := by
  have h := μ.condEntropy_nonneg Y (fun ω => f (Y ω))
  rw [condEntropy, μ.entropy_pair_comm, μ.entropy_deterministic_pair] at h
  linarith
theorem product_expect (P : FiniteProb A) (Q : FiniteProb B) (f : A × B → ℝ) :
    (P.product Q).expect f = P.expect (fun a => Q.expect (fun b => f (a,b))) := by
  simp only [expect, product, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
theorem product_map_fst (P : FiniteProb A) (Q : FiniteProb B) :
    (P.product Q).map Prod.fst = P := by
  ext a
  change (P.product Q).expect (fun ab => bit (ab.1 = a)) = _
  rw [product_expect]
  simp only [expect_const]
  simp [expect, bit]
theorem product_map_snd (P : FiniteProb A) (Q : FiniteProb B) :
    (P.product Q).map Prod.snd = Q := by
  ext b
  change (P.product Q).expect (fun ab => bit (ab.2 = b)) = _
  rw [product_expect]
  change P.expect (fun _ => Q.expect (fun b' => bit (b' = b))) = Q.weight b
  have h : Q.expect (fun b' => bit (b' = b)) = Q.weight b := by simp [expect, bit]
  rw [h, expect_const]
theorem dominated_marginalProduct (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) :
    (μ.map (fun ω => (X ω,Y ω))).Dominated ((μ.map X).product (μ.map Y)) := by
  intro ab hab
  have hx := lt_of_lt_of_le hab (μ.prob_mono (fun _ h => congrArg Prod.fst h))
  have hy := lt_of_lt_of_le hab (μ.prob_mono (fun _ h => congrArg Prod.snd h))
  exact mul_pos hx hy
theorem kl_marginalProduct (μ : FiniteProb Ω) (X : Ω → A) (Y : Ω → B) :
    (μ.map (fun ω => (X ω,Y ω))).kl ((μ.map X).product (μ.map Y)) =
      μ.entropyOf X + μ.entropyOf Y - μ.entropyOf (fun ω => (X ω,Y ω)) := by
  change (μ.map (fun ω => (X ω,Y ω))).expect _ = _
  rw [μ.expect_map]
  simp only [entropyOf_eq_expect, ← μ.expect_add, ← μ.expect_sub]
  apply μ.expect_congr_on_support
  intro ω hω
  have hx := ne_of_gt (μ.map_weight_pos X hω)
  have hy := ne_of_gt (μ.map_weight_pos Y hω)
  change Real.log _ - Real.log (_ * _) = _
  rw [Real.log_mul hx hy]
  ring
theorem product_entropy (P : FiniteProb A) (Q : FiniteProb B) :
    (P.product Q).entropy = P.entropy + Q.entropy := by
  have h := (P.product Q).kl_marginalProduct Prod.fst Prod.snd
  have hid : (fun ab : A × B => (ab.1,ab.2)) = id := rfl
  rw [hid, map_id, product_map_fst, product_map_snd] at h
  simp only [kl, sub_self, mul_zero, Finset.sum_const_zero, entropyOf,
    product_map_fst, product_map_snd, map_id] at h
  linarith
theorem reveal_gain_symm (μ : FiniteProb Ω) (Y : Ω → A) (X : Ω → B) (Z : Ω → T) :
    μ.condEntropy Y Z - μ.condEntropy Y (fun ω => (Z ω,X ω)) =
      μ.condEntropy X Z - μ.condEntropy X (fun ω => (Z ω,Y ω)) := by
  have h1 := μ.entropy_pair_comm Z X
  have h2 := μ.entropy_pair_comm Z Y
  have h3 := μ.entropyOf_same_fibers (fun ω => (Y ω,Z ω,X ω))
    (fun ω => (X ω,Z ω,Y ω)) (by intro ω ω'; simp only [Prod.mk.injEq]; tauto)
  simp only [condEntropy]
  linarith
theorem reveal_gain_nonneg (μ : FiniteProb Ω) (Y : Ω → A) (X : Ω → B) (Z : Ω → T) :
    0 ≤ μ.condEntropy Y Z - μ.condEntropy Y (fun ω => (Z ω,X ω)) :=
  sub_nonneg.mpr (μ.conditioning_reduces Y Z X)
theorem reveal_gain_pair (μ : FiniteProb Ω) (Y : Ω → A) (W : Ω → C)
    (X : Ω → B) (Z : Ω → T) :
    μ.condEntropy Y Z - μ.condEntropy Y (fun ω => (Z ω,X ω)) ≤
      μ.condEntropy (fun ω => (Y ω,W ω)) Z -
        μ.condEntropy (fun ω => (Y ω,W ω)) (fun ω => (Z ω,X ω)) := by
  rw [μ.reveal_gain_symm Y X Z, μ.reveal_gain_symm (fun ω => (Y ω,W ω)) X Z]
  have h := μ.conditioning_reduces X (fun ω => (Z ω,Y ω)) W
  have he := μ.entropyOf_same_fibers (fun ω => (X ω,((Z ω,Y ω),W ω)))
    (fun ω => (X ω,(Z ω,(Y ω,W ω)))) (by intro ω ω'; simp only [Prod.mk.injEq]; tauto)
  have he' := μ.entropy_pair_assoc Z Y W
  simp only [condEntropy] at h ⊢
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C I : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype I] [DecidableEq I]
theorem nonempty (P : FiniteProb Ω) : Nonempty Ω := by
  by_contra h
  haveI : IsEmpty Ω := not_nonempty_iff.mp h
  have ht := P.total
  simp at ht
theorem map_equiv_weight (μ : FiniteProb Ω) (e : Ω ≃ A) (a : A) :
    (μ.map e).weight a = μ.weight (e.symm a) := by
  change μ.prob (fun ω => e ω = a) = _
  rw [μ.prob_congr (fun ω => e.apply_eq_iff_eq_symm_apply)]
  simp [prob, expect, bit]
theorem entropyOf_map (μ : FiniteProb Ω) (X : Ω → A) (f : A → B) :
    (μ.map X).entropyOf f = μ.entropyOf (fun ω => f (X ω)) := by
  unfold entropyOf
  rw [map_comp]
theorem condEntropy_map (μ : FiniteProb Ω) (X : Ω → A) (f : A → B) (g : A → C) :
    (μ.map X).condEntropy f g = μ.condEntropy (fun ω => f (X ω)) (fun ω => g (X ω)) := by
  simp only [condEntropy, entropyOf_map]
theorem pi_splitAt {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (i : I) :
    (pi P).map (Equiv.piSplitAt i T) =
      (P i).product (pi (fun j : {j // j ≠ i} => P j.val)) := by
  ext ab
  rw [map_equiv_weight]
  change (∏ j, (P j).weight ((Equiv.piSplitAt i T).symm ab j)) =
    (P i).weight ab.1 * ∏ j : {j // j ≠ i}, (P j.val).weight (ab.2 j)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  congr 1
  · simp [Equiv.piSplitAt]
  · apply Finset.prod_congr rfl
    intro j _
    simp [Equiv.piSplitAt, j.property]
theorem product_map_second (P : FiniteProb A) (Q : FiniteProb B) (f : B → C) :
    (P.product Q).map (fun ab => (ab.1,f ab.2)) = P.product (Q.map f) := by
  ext ac
  change (P.product Q).expect (fun ab => bit ((ab.1,f ab.2) = ac)) = _
  rw [product_expect]
  have he (a : A) (b : B) : bit ((a,f b) = ac) = bit (a = ac.1) * bit (f b = ac.2) := by
    by_cases ha : a = ac.1 <;> by_cases hb : f b = ac.2 <;> simp [bit, Prod.ext_iff, ha, hb]
  simp only [he, expect_mul]
  change P.expect (fun a => bit (a = ac.1) * (Q.map f).weight ac.2) = _
  simp [expect, bit, product]
theorem product_condEntropy_first_second (P : FiniteProb A) (Q : FiniteProb B) (f : B → C) :
    (P.product Q).condEntropy Prod.fst (fun ab => f ab.2) = P.entropy := by
  have hg : (P.product Q).map (fun ab => f ab.2) = Q.map f := by
    rw [← map_comp _ Prod.snd f, product_map_snd]
  simp only [condEntropy, entropyOf, product_map_second, hg, product_entropy]
  ring
def DoesNotRead {T : I → Type*} (Y : (∀ i, T i) → A) (i : I) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → Y x = Y y
theorem coordinate_condEntropy {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (i : I) (Y : (∀ i, T i) → A)
    (hY : DoesNotRead Y i) :
    (pi P).condEntropy (fun x => x i) Y = (P i).entropy := by
  let ai : T i := Classical.choice (P i).nonempty
  let f : (∀ j : {j // j ≠ i}, T j.val) → A :=
    fun z => Y ((Equiv.piSplitAt i T).symm (ai,z))
  have hf (x : ∀ i, T i) : Y x = f (fun j => x j.val) := by
    apply hY
    intro j hj
    simp [Equiv.piSplitAt, hj]
  have hm := (pi P).condEntropy_map (Equiv.piSplitAt i T) Prod.fst (fun ab => f ab.2)
  rw [pi_splitAt, product_condEntropy_first_second] at hm
  have he : (fun x => f (fun j => x j.val)) = Y := funext (fun x => (hf x).symm)
  simpa only [Equiv.piSplitAt_apply, he] using hm.symm
theorem condEntropy_same_fibers (μ : FiniteProb Ω) (X : Ω → A)
    (Y : Ω → B) (Z : Ω → C) (h : ∀ ω ω', Y ω = Y ω' ↔ Z ω = Z ω') :
    μ.condEntropy X Y = μ.condEntropy X Z := by
  have hj := μ.entropyOf_same_fibers (fun ω => (X ω,Y ω)) (fun ω => (X ω,Z ω))
    (by intro ω ω'; simp only [Prod.mk.injEq, h ω ω'])
  simp only [condEntropy, hj, μ.entropyOf_same_fibers Y Z h]
theorem condEntropy_refinement (μ : FiniteProb Ω) (X : Ω → A)
    (Y : Ω → B) (Z : Ω → C) (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    μ.condEntropy X Z ≤ μ.condEntropy X Y := by
  have he := μ.condEntropy_same_fibers X (fun ω => (Y ω,Z ω)) Z (by
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨And.right, fun hz => ⟨h ω ω' hz,hz⟩⟩)
  rw [← he]
  exact μ.conditioning_reduces X Y Z
theorem condEntropy_of_determined (μ : FiniteProb Ω) (X : Ω → A)
    (Y : Ω → B) (h : ∀ ω ω', Y ω = Y ω' → X ω = X ω') :
    μ.condEntropy X Y = 0 := by
  have he := μ.entropyOf_same_fibers (fun ω => (X ω,Y ω)) Y (by
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨And.right, fun hy => ⟨h ω ω' hy,hy⟩⟩)
  simp only [condEntropy, he, sub_self]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def groupInputs {S J : Type*} {T : S → Type*} (owner : S → J) :
    (∀ s, T s) ≃ (∀ j, ∀ s : {s // owner s = j}, T s.val) where
  toFun x _ s := x s.val
  invFun x s := x (owner s) ⟨s,rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext j s
    rcases s with ⟨s,hs⟩
    cases hs
    rfl
namespace FiniteProb
variable {S J : Type*} {T : S → Type*} [Fintype S] [Fintype J] [∀ s, Fintype (T s)]
  [DecidableEq S] [DecidableEq J]
theorem pi_grouped (P : ∀ s, FiniteProb (T s)) (owner : S → J) :
    (pi P).map (groupInputs (T := T) owner) =
      pi (fun j => pi (fun s : {s // owner s = j} => P s.val)) := by
  ext x
  rw [map_equiv_weight]
  change (∏ s, (P s).weight (x (owner s) ⟨s,rfl⟩)) =
    ∏ j, ∏ s : {s // owner s = j}, (P s.val).weight (x j s)
  rw [← Fintype.prod_fiberwise owner (fun s => (P s).weight (x (owner s) ⟨s,rfl⟩))]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  rintro ⟨s,hs⟩ _
  cases hs
  rfl
theorem grouped_independent (P : ∀ s, FiniteProb (T s)) (owner : S → J) :
    (pi P).Independent (fun j x => (fun s : {s // owner s = j} => x s.val)) := by
  have h : ((pi P).map (groupInputs (T := T) owner)).Independent (fun j x => x j) := by
    rw [pi_grouped]
    exact pi_independent _
  simp only [Independent, expect_map] at h ⊢
  exact h
theorem Independent.option_some {Ω I : Type*} [Fintype Ω] [Fintype I]
    {T : Option I → Type*} {μ : FiniteProb Ω} {X : ∀ i, Ω → T i}
    (h : μ.Independent X) : μ.Independent (fun i : I => X (some i)) := by
  intro f
  have he := h (fun i => match i with | none => fun _ => (1:ℝ) | some i => f i)
  simpa only [Fintype.prod_option, one_mul, expect_const] using he
theorem disjoint_blocks_independent {B : J → Type*} (P : ∀ s, FiniteProb (T s))
    (owner : S → Option J) (f : ∀ j, (∀ s : {s // owner s = some j}, T s.val) → B j) :
    (pi P).Independent (fun j x => f j (fun s => x s.val)) :=
  ((grouped_independent P owner).option_some).comp f
end FiniteProb
end
end MISLocal
end


