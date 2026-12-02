-- Prove2me | solution 1 for MindUploadTheory.finite_test_certifies_emulation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:42:02.421476+00:00
-- url     : https://prove2.me/submissions/02eed8b3-5dfc-4af5-bc4e-72c82d66aedb

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

/-!
Finite test for emulation: two machines with `n` and `m` states that agree on every word of
length at most `n + m - 2` agree on every word.

We put both machines side by side on the state type `Fin n ⊕ Fin m` (which has `n + m`
states) and apply Moore's bound to the pair of start states.

We write `R_k p q` (`MooreAgree step out k p q`) for agreement on all words of length `≤ k`.
The number of `R_k`-classes is counted as the size of the image of the signature map
`s ↦ (w ↦ if |w| ≤ k then some (out (w.foldl step s)) else none)`.
-/

/-- Agreement of two states on all input words of length at most `k`. -/
def MooreAgree {S I O : Type*} (step : S → I → S) (out : S → O) (k : ℕ) (p q : S) : Prop :=
  ∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)

/-- Once `R_k ⊆ R_{k+1}`, agreement up to length `k` gives agreement on every word. -/
theorem mooreAgree_plateau {S I O : Type*} (step : S → I → S) (out : S → O) (k : ℕ)
    (h : ∀ p q : S, MooreAgree step out k p q → MooreAgree step out (k + 1) p q) :
    ∀ p q : S, MooreAgree step out k p q →
      ∀ w : List I, out (w.foldl step p) = out (w.foldl step q) := by
  intro p q hpq w
  induction w generalizing p q with
  | nil => exact hpq [] (Nat.zero_le k)
  | cons i w ih =>
    have hsucc : MooreAgree step out k (step p i) (step q i) := by
      intro u hu
      have hlen : (i :: u).length ≤ k + 1 := by
        simp only [List.length_cons]
        omega
      simpa only [List.foldl_cons] using h p q hpq (i :: u) hlen
    simpa only [List.foldl_cons] using ih (step p i) (step q i) hsucc

/-- The length-`k` signature of a state. -/
def mooreSig {S I O : Type*} (step : S → I → S) (out : S → O) (k : ℕ) (s : S) :
    List I → Option O :=
  fun w => if w.length ≤ k then some (out (w.foldl step s)) else none

/-- Truncate a signature to words of length at most `k`. -/
def mooreTrunc {I O : Type*} (k : ℕ) (g : List I → Option O) : List I → Option O :=
  fun w => if w.length ≤ k then g w else none

theorem mooreSig_eq_iff {S I O : Type*} (step : S → I → S) (out : S → O) (k : ℕ) (p q : S) :
    mooreSig step out k p = mooreSig step out k q ↔ MooreAgree step out k p q := by
  constructor
  · intro h w hw
    have := congrFun h w
    simpa [mooreSig, hw] using this
  · intro h
    funext w
    by_cases hw : w.length ≤ k
    · simp [mooreSig, hw, h w hw]
    · simp [mooreSig, hw]

theorem mooreTrunc_comp_sig {S I O : Type*} (step : S → I → S) (out : S → O) (k : ℕ) :
    mooreTrunc k ∘ mooreSig step out (k + 1) = mooreSig step out k := by
  funext s w
  by_cases hw : w.length ≤ k
  · have hw' : w.length ≤ k + 1 := by omega
    simp [mooreTrunc, mooreSig, hw, hw']
  · simp [mooreTrunc, mooreSig, hw]

theorem mooreCard_le {S I O : Type*} [Fintype S] [DecidableEq (List I → Option O)]
    (step : S → I → S) (out : S → O) (k : ℕ) :
    (Finset.univ.image (mooreSig step out k)).card ≤ Fintype.card S :=
  Finset.card_image_le.trans (le_of_eq Finset.card_univ)

theorem mooreCard_strict {S I O : Type*} [Fintype S] [DecidableEq (List I → Option O)]
    (step : S → I → S) (out : S → O) (k : ℕ) (a b : S)
    (hab : MooreAgree step out k a b) (hnab : ¬ MooreAgree step out (k + 1) a b) :
    (Finset.univ.image (mooreSig step out k)).card <
      (Finset.univ.image (mooreSig step out (k + 1))).card := by
  have hk := (mooreSig_eq_iff step out k a b).mpr hab
  rw [← mooreTrunc_comp_sig step out k, ← Finset.image_image]
  refine lt_of_le_of_ne Finset.card_image_le ?_
  intro heq
  rw [Finset.card_image_iff] at heq
  apply hnab
  rw [← mooreSig_eq_iff]
  refine heq ?_ ?_ ?_
  · simp
  · simp
  · rw [← mooreTrunc_comp_sig step out k] at hk
    exact hk

theorem mooreCard_zero {S I O : Type*} [Fintype S] [DecidableEq (List I → Option O)]
    (step : S → I → S) (out : S → O) (a b : S) (hab : out a ≠ out b) :
    2 ≤ (Finset.univ.image (mooreSig step out 0)).card := by
  rw [Nat.succ_le_iff, Finset.one_lt_card]
  refine ⟨mooreSig step out 0 a, Finset.mem_image_of_mem _ (Finset.mem_univ a),
    mooreSig step out 0 b, Finset.mem_image_of_mem _ (Finset.mem_univ b), ?_⟩
  intro h
  have := congrFun h []
  simp [mooreSig] at this
  exact hab this

/-- Moore's bound for an arbitrary finite state type. -/
theorem moore_bound {S I O : Type*} [Fintype S] (step : S → I → S) (out : S → O) (p q : S)
    (hd : ∃ w : List I, out (w.foldl step p) ≠ out (w.foldl step q)) :
    ∃ w : List I, w.length ≤ Fintype.card S - 2 ∧
      out (w.foldl step p) ≠ out (w.foldl step q) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hd
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ k, c k = (Finset.univ.image (mooreSig step out k)).card :=
    ⟨_, fun _ => rfl⟩
  have hle : ∀ k, c k ≤ Fintype.card S := fun k => (hc k).symm ▸ mooreCard_le step out k
  have h2 : 2 ≤ c 0 := (hc 0).symm ▸ mooreCard_zero step out _ _ hw₀
  -- Pigeonhole: the class count cannot increase strictly `card S - 1` times in a row.
  have hplat : ∃ j, j < Fintype.card S - 1 ∧ c (j + 1) ≤ c j := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j, j ≤ Fintype.card S - 1 → c 0 + j ≤ c j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := hcon j (by omega)
        have h3 := ih (by omega)
        omega
    have h4 := key (Fintype.card S - 1) le_rfl
    have h5 := hle (Fintype.card S - 1)
    omega
  obtain ⟨j, hj, hcj⟩ := hplat
  have hstable : ∀ a b, MooreAgree step out j a b → MooreAgree step out (j + 1) a b := by
    intro a b hab
    by_contra hnab
    have h6 := mooreCard_strict step out j a b hab hnab
    rw [← hc, ← hc] at h6
    omega
  have hnot : ¬ MooreAgree step out j p q := by
    intro hpq
    exact hw₀ (mooreAgree_plateau step out j hstable p q hpq w₀)
  unfold MooreAgree at hnot
  push Not at hnot
  obtain ⟨w, hwlen, hw⟩ := hnot
  exact ⟨w, by omega, hw⟩

/-- Run two machines side by side on the disjoint union of their state types. -/
def sumStep {A B I : Type*} (f : A → I → A) (g : B → I → B) : A ⊕ B → I → A ⊕ B
  | Sum.inl a, i => Sum.inl (f a i)
  | Sum.inr b, i => Sum.inr (g b i)

theorem foldl_sumStep_inl {A B I : Type*} (f : A → I → A) (g : B → I → B) (w : List I) (a : A) :
    w.foldl (sumStep f g) (Sum.inl a) = Sum.inl (w.foldl f a) := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih => exact ih (f a i)

theorem foldl_sumStep_inr {A B I : Type*} (f : A → I → A) (g : B → I → B) (w : List I) (b : B) :
    w.foldl (sumStep f g) (Sum.inr b) = Sum.inr (w.foldl g b) := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => exact ih (g b i)

theorem solution {I O : Type*} (n m : Nat)
    (step₁ : Fin n → I → Fin n) (out₁ : Fin n → O)
    (step₂ : Fin m → I → Fin m) (out₂ : Fin m → O) (p : Fin n) (q : Fin m)
    (h : ∀ w : List I, w.length ≤ n + m - 2 →
      out₁ (w.foldl step₁ p) = out₂ (w.foldl step₂ q)) :
    ∀ w : List I, out₁ (w.foldl step₁ p) = out₂ (w.foldl step₂ q) := by
  intro w
  by_contra hne
  have hd : ∃ u : List I,
      Sum.elim out₁ out₂ (u.foldl (sumStep step₁ step₂) (Sum.inl p)) ≠
        Sum.elim out₁ out₂ (u.foldl (sumStep step₁ step₂) (Sum.inr q)) := by
    refine ⟨w, ?_⟩
    rw [foldl_sumStep_inl, foldl_sumStep_inr, Sum.elim_inl, Sum.elim_inr]
    exact hne
  obtain ⟨u, hulen, hu⟩ := moore_bound (sumStep step₁ step₂) (Sum.elim out₁ out₂)
    (Sum.inl p) (Sum.inr q) hd
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hulen
  rw [foldl_sumStep_inl, foldl_sumStep_inr, Sum.elim_inl, Sum.elim_inr] at hu
  exact hu (h u hulen)
