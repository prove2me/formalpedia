-- Prove2me | solution 1 for InfoCausalityGW.eq_A1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:49:24.767316+00:00
-- url     : https://prove2.me/submissions/dd94d1c9-bf50-4c75-81ac-d32138c734d0

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace InfoCausalityGW.EqA1

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-! ### Sums over tuples -/

lemma sum_fin1 {β : Type} [Fintype β] (f : (Fin 1 → β) → ℝ) :
    ∑ a, f a = ∑ o, f (fun _ => o) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) β) _ _ (fun a => ?_)
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i, Equiv.funUnique_apply]
  rfl

lemma sum_snoc {n : ℕ} {β : Type} [Fintype β] (f : (Fin (n + 1 + 1) → β) → ℝ) :
    ∑ a : Fin (n + 1) → β, ∑ c : β, f (Fin.snoc (α := fun _ => β) a c) = ∑ a', f a' := by
  rw [← (Fin.snocEquiv (fun _ => β)).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma marg_sum {n : ℕ} {β : Type} [Fintype β] (g : (Fin (n + 1) → β) → ℝ) :
    ∑ o : β, ∑ a : Fin (n + 1) → β, (if a 0 = o then g a else 0) = ∑ a, g a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-! ### `GW 0` -/

lemma ns_swap (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) : IsNonSignaling P.swap := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun b a y x => h1 a b x y, fun y x => ?_, fun a y y' x => ?_, fun b y x x' => ?_⟩
  · simp only [Behavior.swap]
    rw [Finset.sum_comm]
    exact h2 x y
  · simp only [Behavior.swap]
    exact h4 a x y y'
  · simp only [Behavior.swap]
    exact h3 b x x' y

lemma gw0_ext (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) :
    IsSymNSExtension (n := 0) (fun a b x y => P (a 0) b (x 0) y) P := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨⟨fun a b x y => h1 _ _ _ _, fun x y => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [sum_fin1 (fun a => ∑ b, P (a 0) b (x 0) y)]
    exact h2 _ _
  · intro S x x' hxx' a₀ b y
    by_cases h0 : (0 : Fin 1) ∈ S
    · simp only [hxx' 0 h0]
    · have hS : ∀ a : Fin 1 → OA, (∀ i ∈ S, a i = a₀ i) ↔ True := fun a =>
        iff_true_intro fun i hi => absurd (by rwa [Fin.fin_one_eq_zero i] at hi) h0
      simp only [hS, if_true]
      rw [sum_fin1 (fun a => P (a 0) b (x 0) y), sum_fin1 (fun a => P (a 0) b (x' 0) y)]
      exact h3 b _ _ y
  · intro S x x' hxx' a₀ y y'
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hc : ∀ a : Fin 1 → OA, (∀ i ∈ S, a i = a₀ i) ↔ a 0 = a₀ 0 := by
        intro a
        constructor
        · intro h; exact h 0 h0
        · intro h i _; rw [Fin.fin_one_eq_zero i]; exact h
      simp only [hc]
      rw [sum_fin1 (fun a => if a 0 = a₀ 0 then ∑ b, P (a 0) b (x 0) y else 0),
        sum_fin1 (fun a => if a 0 = a₀ 0 then ∑ b, P (a 0) b (x' 0) y' else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hxx' 0 h0]
      exact h4 _ _ y y'
    · have hS : ∀ a : Fin 1 → OA, (∀ i ∈ S, a i = a₀ i) ↔ True := fun a =>
        iff_true_intro fun i hi => absurd (by rwa [Fin.fin_one_eq_zero i] at hi) h0
      simp only [hS, if_true]
      rw [sum_fin1 (fun a => ∑ b, P (a 0) b (x 0) y),
        sum_fin1 (fun a => ∑ b, P (a 0) b (x' 0) y'), h2, h2]
  · intro σ a b x y
    simp only [Function.comp_apply, Fin.fin_one_eq_zero (σ 0)]
  · intro a₀ b x y
    rw [sum_fin1 (fun a => if a 0 = a₀ then P (a 0) b (x 0) y else 0)]
    simp

lemma ns_of_ext0 [Nonempty OA] (P : Behavior IA IB OA OB) (Q : ExtBehavior 0 IA IB OA OB)
    (hQ : IsSymNSExtension Q P) : IsNonSignaling P := by
  obtain ⟨⟨hnn, hnorm, hc, hd⟩, _, hext⟩ := hQ
  have hP : ∀ a b x y, P a b x y = ∑ a', (if a' 0 = a then Q a' b (fun _ => x) y else 0) :=
    fun a b x y => (hext a b (fun _ => x) y).symm
  have hB : ∀ b x y, ∑ a, P a b x y = ∑ a', Q a' b (fun _ => x) y := by
    intro b x y
    simp only [hP]
    exact marg_sum (fun a' => Q a' b (fun _ => x) y)
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · rw [hP]
    exact Finset.sum_nonneg fun a' _ => by split_ifs <;> simp [hnn]
  · rw [Finset.sum_comm]
    simp only [hB]
    rw [Finset.sum_comm]
    exact hnorm _ y
  · rw [hB, hB]
    have := hc ∅ (fun _ => x) (fun _ => x') (by simp) (fun _ => Classical.arbitrary OA) b y
    simpa using this
  · have hA : ∀ y, ∑ b, P a b x y =
        ∑ a', (if a' 0 = a then ∑ b, Q a' b (fun _ => x) y else 0) := by
      intro y
      simp only [hP]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      split_ifs <;> simp
    rw [hA, hA]
    have := hd {0} (fun _ => x) (fun _ => x) (by simp) (fun _ => a) y y'
    simpa using this


/-! ### Convexity -/

lemma ite_combo (c : Prop) [Decidable c] (s t A B : ℝ) :
    (if c then s * A + t * B else 0) = s * (if c then A else 0) + t * (if c then B else 0) := by
  split_ifs <;> ring

lemma isSymNSExt_combo {n : ℕ} (Q1 Q2 : ExtBehavior n IA IB OA OB)
    (P1 P2 : Behavior IA IB OA OB) (h1 : IsSymNSExtension Q1 P1) (h2 : IsSymNSExtension Q2 P2)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsSymNSExtension (s • Q1 + t • Q2) (s • P1 + t • P2) := by
  obtain ⟨⟨h1nn, h1norm, h1c, h1d⟩, h1sym, h1ext⟩ := h1
  obtain ⟨⟨h2nn, h2norm, h2c, h2d⟩, h2sym, h2ext⟩ := h2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := h1nn a b x y
    have := h2nn a b x y
    positivity
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h1norm, h2norm]
    linarith
  · intro S x x' hxx' a₀ b y
    have e1 := h1c S x x' hxx' a₀ b y
    have e2 := h2c S x x' hxx' a₀ b y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_combo, Finset.sum_add_distrib,
      ← Finset.mul_sum, e1, e2]
  · intro S x x' hxx' a₀ y y'
    have e1 := h1d S x x' hxx' a₀ y y'
    have e2 := h2d S x x' hxx' a₀ y y'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ite_combo, e1, e2]
  · intro σ a b x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1sym σ a b x y, h2sym σ a b x y]
  · intro a₀ b x y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_combo, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [h1ext a₀ b x y, h2ext a₀ b x y]

lemma convex_GW (n : ℕ) : Convex ℝ (GW n : Set (Behavior IA IB OA OB)) := by
  intro P1 hP1 P2 hP2 s t hs ht hst
  obtain ⟨⟨QA1, hA1⟩, ⟨QB1, hB1⟩⟩ := hP1
  obtain ⟨⟨QA2, hA2⟩, ⟨QB2, hB2⟩⟩ := hP2
  refine ⟨⟨s • QA1 + t • QA2, isSymNSExt_combo _ _ _ _ hA1 hA2 s t hs ht hst⟩,
    ⟨s • QB1 + t • QB2, ?_⟩⟩
  have : (s • P1 + t • P2).swap = s • P1.swap + t • P2.swap := by
    funext b a y x
    rfl
  rw [this]
  exact isSymNSExt_combo _ _ _ _ hB1 hB2 s t hs ht hst

/-! ### Deterministic behaviours -/

lemma sum_det {n : ℕ} (f : Fin (n + 1) → IA) (α : IA → OA) (g : (Fin (n + 1) → OA) → ℝ) :
    ∑ a : Fin (n + 1) → OA, (if ∀ i, a i = α (f i) then (1 : ℝ) else 0) * g a =
      g (fun i => α (f i)) := by
  have h : ∀ a : Fin (n + 1) → OA, (∀ i, a i = α (f i)) ↔ a = fun i => α (f i) :=
    fun a => ⟨fun h => funext h, fun h i => by rw [h]⟩
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma det_ext (n : ℕ) (α : IA → OA) (β : IB → OB) :
    IsSymNSExtension (n := n)
      (fun a b x y => (if ∀ i, a i = α (x i) then (1 : ℝ) else 0) * (if b = β y then 1 else 0))
      (detBehavior α β) := by
  refine ⟨⟨fun a b x y => ?_, fun x y => ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sum_det x α (fun _ => (1 : ℝ))]
  · intro S x x' hxx' a₀ b y
    have hrw : ∀ (z : Fin (n + 1) → IA) (a : Fin (n + 1) → OA),
        (if ∀ i ∈ S, a i = a₀ i then
          (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) * (if b = β y then 1 else 0) else 0) =
        (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) *
          ((if ∀ i ∈ S, a i = a₀ i then 1 else 0) * (if b = β y then 1 else 0)) := by
      intro z a
      split_ifs <;> ring
    simp only [hrw]
    rw [sum_det x α (fun a => (if ∀ i ∈ S, a i = a₀ i then 1 else 0) * (if b = β y then 1 else 0)),
      sum_det x' α (fun a => (if ∀ i ∈ S, a i = a₀ i then 1 else 0) * (if b = β y then 1 else 0))]
    have : (∀ i ∈ S, α (x i) = a₀ i) ↔ (∀ i ∈ S, α (x' i) = a₀ i) := by
      constructor
      · intro h i hi; rw [← hxx' i hi]; exact h i hi
      · intro h i hi; rw [hxx' i hi]; exact h i hi
    simp only [this]
  · intro S x x' hxx' a₀ y y'
    have hrw : ∀ (z : Fin (n + 1) → IA) (w : IB) (a : Fin (n + 1) → OA),
        (if ∀ i ∈ S, a i = a₀ i then ∑ b : OB,
          (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) * (if b = β w then 1 else 0) else 0) =
        (if ∀ i, a i = α (z i) then (1 : ℝ) else 0) * (if ∀ i ∈ S, a i = a₀ i then 1 else 0) := by
      intro z w a
      simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
      split_ifs <;> ring
    simp only [hrw]
    rw [sum_det x α (fun a => if ∀ i ∈ S, a i = a₀ i then 1 else 0),
      sum_det x' α (fun a => if ∀ i ∈ S, a i = a₀ i then 1 else 0)]
    have : (∀ i ∈ S, α (x i) = a₀ i) ↔ (∀ i ∈ S, α (x' i) = a₀ i) := by
      constructor
      · intro h i hi; rw [← hxx' i hi]; exact h i hi
      · intro h i hi; rw [hxx' i hi]; exact h i hi
    simp only [this]
  · intro σ a b x y
    have : (∀ i, (a ∘ σ) i = α ((x ∘ σ) i)) ↔ ∀ i, a i = α (x i) := by
      constructor
      · intro h j
        have := h (σ.symm j)
        simpa using this
      · intro h i
        exact h (σ i)
    simp only [this]
  · intro a₀ b x y
    have hrw : ∀ a : Fin (n + 1) → OA,
        (if a 0 = a₀ then
          (if ∀ i, a i = α (x i) then (1 : ℝ) else 0) * (if b = β y then 1 else 0) else 0) =
        (if ∀ i, a i = α (x i) then (1 : ℝ) else 0) *
          ((if a 0 = a₀ then 1 else 0) * (if b = β y then 1 else 0)) := by
      intro a
      split_ifs <;> ring
    simp only [hrw]
    rw [sum_det x α (fun a => (if a 0 = a₀ then 1 else 0) * (if b = β y then 1 else 0))]
    simp only [detBehavior, eq_comm]

lemma det_swap (α : IA → OA) (β : IB → OB) : (detBehavior α β).swap = detBehavior β α := by
  funext b a y x
  simp only [Behavior.swap, detBehavior, mul_comm]

lemma local_sub (n : ℕ) : (LocalSet : Set (Behavior IA IB OA OB)) ⊆ GW n := by
  intro P hP
  refine convexHull_min ?_ (convex_GW n) hP
  rintro _ ⟨⟨α, β⟩, rfl⟩
  show detBehavior α β ∈ GW n
  have hB := det_ext (IA := IB) (IB := IA) (OA := OB) (OB := OA) n β α
  rw [← det_swap] at hB
  exact ⟨⟨_, det_ext n α β⟩, ⟨_, hB⟩⟩


/-! ### `GW (n+1) ⊆ GW n`: forgetting the last copy -/

lemma snoc_zero' {n : ℕ} {β : Type} (a : Fin (n + 1) → β) (c : β) :
    Fin.snoc (α := fun _ => β) a c 0 = a 0 := by
  have : (0 : Fin (n + 1 + 1)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
  rw [this, Fin.snoc_castSucc]

lemma snoc_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {β : Type} (v : Fin (n + 1) → β)
    (c : β) :
    Fin.snoc (α := fun _ => β) (v ∘ σ) c =
      (Fin.snoc (α := fun _ => β) v c) ∘ (σ.extendDomain (finSuccAboveEquiv (Fin.last (n + 1)))) := by
  have hσ1 : ∀ i, (σ.extendDomain (finSuccAboveEquiv (Fin.last (n + 1)))) (Fin.castSucc i) =
      Fin.castSucc (σ i) := by
    intro i
    have := Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv (Fin.last (n + 1))) i
    simpa [finSuccAboveEquiv_apply, Fin.succAbove_last] using this
  have hσ2 : (σ.extendDomain (finSuccAboveEquiv (Fin.last (n + 1)))) (Fin.last (n + 1)) =
      Fin.last (n + 1) :=
    Equiv.Perm.extendDomain_apply_not_subtype σ _ (by simp)
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Function.comp_apply, hσ2, Fin.snoc_last]
  · simp only [Function.comp_apply, hσ1, Fin.snoc_castSucc]

lemma mem_castSucc_iff {n : ℕ} {β : Type} (S : Finset (Fin (n + 1))) (a : Fin (n + 1 + 1) → β)
    (a₀ : Fin (n + 1) → β) :
    (∀ i ∈ S.map Fin.castSuccEmb, a i = Fin.snoc (α := fun _ => β) a₀ (a₀ 0) i) ↔
      ∀ i ∈ S, a (Fin.castSucc i) = a₀ i := by
  simp only [Finset.mem_map, Fin.coe_castSuccEmb, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Fin.snoc_castSucc]

lemma ext_down [Nonempty IA] (n : ℕ) (P : Behavior IA IB OA OB)
    (Q : ExtBehavior (n + 1) IA IB OA OB) (hQ : IsSymNSExtension Q P) :
    ∃ Q' : ExtBehavior n IA IB OA OB, IsSymNSExtension Q' P := by
  obtain ⟨⟨hnn, hnorm, hc, hd⟩, hsym, hext⟩ := hQ
  refine ⟨fun a b x y => ∑ c, Q (Fin.snoc (α := fun _ => OA) a c) b
      (Fin.snoc (α := fun _ => IA) x (Classical.arbitrary IA)) y, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b x y
    exact Finset.sum_nonneg fun c _ => hnn _ _ _ _
  · intro x y
    simp only
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [sum_snoc (fun a' => ∑ b, Q a' b (Fin.snoc (α := fun _ => IA) x (Classical.arbitrary IA)) y)]
    exact hnorm _ y
  · intro S x x' hxx' a₀ b y
    have key : ∀ z : Fin (n + 1) → IA,
        (∑ a, if ∀ i ∈ S, a i = a₀ i then ∑ c, Q (Fin.snoc (α := fun _ => OA) a c) b
            (Fin.snoc (α := fun _ => IA) z (Classical.arbitrary IA)) y else 0) =
          ∑ a', if ∀ i ∈ S.map Fin.castSuccEmb, a' i = Fin.snoc (α := fun _ => OA) a₀ (a₀ 0) i
            then Q a' b (Fin.snoc (α := fun _ => IA) z (Classical.arbitrary IA)) y else 0 := by
      intro z
      rw [← sum_snoc]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mem_castSucc_iff, Fin.snoc_castSucc]
      split_ifs <;> simp
    simp only
    rw [key x, key x']
    apply hc
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Fin.snoc_castSucc]
    exact hxx'
  · intro S x x' hxx' a₀ y y'
    have key : ∀ (z : Fin (n + 1) → IA) (w : IB),
        (∑ a, if ∀ i ∈ S, a i = a₀ i then ∑ b, ∑ c, Q (Fin.snoc (α := fun _ => OA) a c) b
            (Fin.snoc (α := fun _ => IA) z (Classical.arbitrary IA)) w else 0) =
          ∑ a', if ∀ i ∈ S.map Fin.castSuccEmb, a' i = Fin.snoc (α := fun _ => OA) a₀ (a₀ 0) i
            then ∑ b, Q a' b (Fin.snoc (α := fun _ => IA) z (Classical.arbitrary IA)) w
            else 0 := by
      intro z w
      rw [← sum_snoc]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mem_castSucc_iff, Fin.snoc_castSucc]
      split_ifs
      · exact Finset.sum_comm
      · simp
    simp only
    rw [key x y, key x' y']
    apply hd
    simp only [Finset.mem_map, Fin.coe_castSuccEmb, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Fin.snoc_castSucc]
    exact hxx'
  · intro σ a b x y
    simp only
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [snoc_comp_perm σ a c, snoc_comp_perm σ x (Classical.arbitrary IA)]
    exact hsym _ _ _ _ _
  · intro a₀ b x y
    have : (∑ a, if a 0 = a₀ then ∑ c, Q (Fin.snoc (α := fun _ => OA) a c) b
        (Fin.snoc (α := fun _ => IA) x (Classical.arbitrary IA)) y else 0) =
        ∑ a', if a' 0 = a₀ then
          Q a' b (Fin.snoc (α := fun _ => IA) x (Classical.arbitrary IA)) y else 0 := by
      rw [← sum_snoc]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [snoc_zero']
      split_ifs <;> simp
    simp only
    rw [this, hext a₀ b _ y, snoc_zero']

end InfoCausalityGW.EqA1

open InfoCausalityGW.EqA1

/-- **Eq. (A1)** (arXiv:2610.06604v1, p. 13): `L ⊆ GW_{n+1} ⊆ GW_n ⊆ ⋯ ⊆ GW_0 = NS`, in every
Bell scenario: every local behaviour lies in every `GW n`, `GW (n+1) ⊆ GW n`, and `GW 0` is the
set of normalized non-signalling behaviours. -/
theorem solution {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ n : ℕ, (LocalSet : Set (Behavior IA IB OA OB)) ⊆ GW n) ∧
    (∀ n : ℕ, (GW (n + 1) : Set (Behavior IA IB OA OB)) ⊆ GW n) ∧
    (GW 0 : Set (Behavior IA IB OA OB)) = {P | IsNonSignaling P} := by
  refine ⟨fun n => local_sub n, fun n P hP => ?_, ?_⟩
  · obtain ⟨⟨QA, hA⟩, ⟨QB, hB⟩⟩ := hP
    exact ⟨ext_down n P QA hA, ext_down n P.swap QB hB⟩
  · ext P
    constructor
    · rintro ⟨⟨QA, hA⟩, _⟩
      exact ns_of_ext0 P QA hA
    · intro hP
      exact ⟨⟨_, gw0_ext P hP⟩, ⟨_, gw0_ext P.swap (ns_swap P hP)⟩⟩
