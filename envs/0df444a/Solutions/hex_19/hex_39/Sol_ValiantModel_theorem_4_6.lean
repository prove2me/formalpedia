-- Prove2me | solution 1 for ValiantModel.theorem_4_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:12:59.191159+00:00
-- url     : https://prove2.me/submissions/f178d602-3113-433f-b1db-2d249ffa1e8e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8d.hex_e5.Def_HighDimProb_Chaining_VcDim
import Definitions.hex_24.hex_73.Def_ValiantModel_Learnable
import Definitions.hex_42.hex_ee.Def_ValiantModel_IsWeakScheme
import Definitions.hex_2c.hex_a7.Def_ValiantModel_IsCompressionScheme
import Theorems.hex_34.hex_15.Thm_ValiantModel_theorem_4_7

section
open HighDimProb.Chaining

namespace ValiantModel.Dev.T46

def graft {d : ℕ} : Strategy d → (List (Point d × Bool) → Strategy d) → Strategy d
  | .leaf, f => f []
  | .node x l r, f =>
      .node x (graft l fun t => f ((x, false) :: t)) (graft r fun t => f ((x, true) :: t))

theorem transcript_graft {d : ℕ} (σ : Strategy d) (f : List (Point d × Bool) → Strategy d)
    (h : Hypothesis d) :
    (graft σ f).transcript h = σ.transcript h ++ (f (σ.transcript h)).transcript h := by
  induction σ generalizing f with
  | leaf => simp [graft, Strategy.transcript]
  | node x l r ihl ihr =>
    cases hx : h x <;> simp [graft, Strategy.transcript, hx, ihl, ihr]

theorem depth_graft {d : ℕ} (σ : Strategy d) (f : List (Point d × Bool) → Strategy d) (K : ℕ)
    (hf : ∀ t, (f t).depth ≤ K) : (graft σ f).depth ≤ σ.depth + K := by
  induction σ generalizing f with
  | leaf => simpa [graft, Strategy.depth] using hf []
  | node x l r ihl ihr =>
    have h1 := ihl (fun t => f ((x, false) :: t)) (fun t => hf _)
    have h2 := ihr (fun t => f ((x, true) :: t)) (fun t => hf _)
    simp only [graft, Strategy.depth]
    omega

theorem closure_mono {d : ℕ} {Hd : Set (Hypothesis d)} {t t' : List (Point d × Bool)}
    (hsub : ∀ p ∈ t, p ∈ t') {x : Point d} (hx : closureOf (transcriptVS Hd t) x = true) :
    closureOf (transcriptVS Hd t') x = true := by
  unfold closureOf at *
  simp only [decide_eq_true_eq] at *
  intro h hh
  exact hx h ⟨hh.1, fun p hp => hh.2 p (hsub p hp)⟩

noncomputable def G (n : ℕ) : ℕ := if n = 0 then 0 else 1 + ⌈Real.logb (3 / 2) (n : ℝ)⌉₊

theorem G_step (n m : ℕ) (hn : 1 ≤ n) (hm : (m : ℝ) ≤ 2 / 3 * n) : G m + 1 ≤ G n := by
  have hGn : G n = 1 + ⌈Real.logb (3 / 2) (n : ℝ)⌉₊ := by
    unfold G; rw [if_neg (by omega)]
  rw [hGn]
  by_cases hm0 : m = 0
  · simp [hm0, G]
  · have hGm : G m = 1 + ⌈Real.logb (3 / 2) (m : ℝ)⌉₊ := by
      unfold G; rw [if_neg hm0]
    rw [hGm]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : Real.logb (3 / 2) (m : ℝ) ≤ Real.logb (3 / 2) (n : ℝ) - 1 := by
      have e : Real.logb (3 / 2) (2 / 3 * n : ℝ) = Real.logb (3 / 2) n - 1 := by
        have : (2 / 3 * n : ℝ) = n / (3 / 2) := by ring
        rw [this, Real.logb_div hnpos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
      rw [← e]
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hm
    have h2 : 0 ≤ Real.logb (3 / 2) (m : ℝ) := Real.logb_nonneg (by norm_num) hm1
    have hb : 1 ≤ Real.logb (3 / 2) (n : ℝ) := by linarith
    have hc : 1 ≤ ⌈Real.logb (3 / 2) (n : ℝ)⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    have h3 : ⌈Real.logb (3 / 2) (m : ℝ)⌉₊ ≤ ⌈Real.logb (3 / 2) (n : ℝ)⌉₊ - 1 := by
      apply Nat.ceil_le.2
      rw [Nat.cast_sub hc]
      have := Nat.le_ceil (Real.logb (3 / 2) (n : ℝ))
      push_cast
      linarith
    omega

theorem main {d : ℕ} (Hd : Set (Hypothesis d)) (qd : ℕ)
    (hw : ∀ S : Finset (Point d), S.Nonempty → (positiveVS Hd S).Nonempty →
      ∃ σ : Strategy d, σ.depth ≤ qd ∧ IsWeakScheme Hd S σ) :
    ∀ n : ℕ, ∀ S : Finset (Point d), S.card = n → (positiveVS Hd S).Nonempty →
      ∃ σ : Strategy d, σ.depth ≤ qd * G n ∧ IsCompressionScheme Hd S σ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hV
  by_cases hS : S.Nonempty
  · obtain ⟨σ0, hd0, hweak⟩ := hw S hS hV
    have hn1 : 1 ≤ n := by rw [← hSn]; exact Finset.card_pos.2 hS
    let S' : List (Point d × Bool) → Finset (Point d) := fun t =>
      S.filter fun x => ¬ closureOf (transcriptVS Hd t) x = true
    have key : ∀ t, ∃ σ' : Strategy d,
        (∃ h0 ∈ positiveVS Hd S, σ0.transcript h0 = t) →
          σ'.depth ≤ qd * (G n - 1) ∧ IsCompressionScheme Hd (S' t) σ' := by
      intro t
      by_cases ht : ∃ h0 ∈ positiveVS Hd S, σ0.transcript h0 = t
      · obtain ⟨h0, hh0, rfl⟩ := ht
        have hw0 := hweak h0 hh0
        have hsum := Finset.card_filter_add_card_filter_not (s := S)
          (fun x => closureOf (transcriptVS Hd (σ0.transcript h0)) x = true)
        have hcard : ((S' (σ0.transcript h0)).card : ℝ) ≤ 2 / 3 * n := by
          have : ((S.filter fun x => closureOf (transcriptVS Hd (σ0.transcript h0)) x = true).card
              : ℝ) + ((S' (σ0.transcript h0)).card : ℝ) = n := by
            rw [← hSn]; exact_mod_cast hsum
          rw [hSn] at hw0
          linarith
        have hlt : (S' (σ0.transcript h0)).card < n := by
          have : ((S' (σ0.transcript h0)).card : ℝ) < n := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            linarith
          exact_mod_cast this
        have hVne : (positiveVS Hd (S' (σ0.transcript h0))).Nonempty :=
          ⟨h0, hh0.1, fun y hy => hh0.2 y (Finset.mem_filter.1 hy).1⟩
        obtain ⟨σ', hd', hcs⟩ := ih _ hlt (S' (σ0.transcript h0)) rfl hVne
        refine ⟨σ', fun _ => ⟨?_, hcs⟩⟩
        exact hd'.trans (Nat.mul_le_mul_left _ (by
          have := G_step n _ hn1 hcard
          omega))
      · exact ⟨.leaf, fun h => absurd h ht⟩
    choose f hf using key
    let f' : List (Point d × Bool) → Strategy d := fun t =>
      if ∃ h0 ∈ positiveVS Hd S, σ0.transcript h0 = t then f t else .leaf
    have hGn : 1 ≤ G n := by unfold G; rw [if_neg (by omega)]; omega
    refine ⟨graft σ0 f', ?_, ?_⟩
    · have := depth_graft σ0 f' (qd * (G n - 1)) (by
        intro t
        by_cases ht : ∃ h0 ∈ positiveVS Hd S, σ0.transcript h0 = t
        · simp only [f', if_pos ht]; exact (hf t ht).1
        · simp [f', if_neg ht, Strategy.depth])
      calc (graft σ0 f').depth ≤ σ0.depth + qd * (G n - 1) := this
        _ ≤ qd + qd * (G n - 1) := by omega
        _ = qd * G n := by
          obtain ⟨g, hg⟩ : ∃ g, G n = g + 1 := ⟨G n - 1, by omega⟩
          rw [hg]; simp [Nat.mul_add]; ring
    · intro h0 hh0 x hx
      have hreach : ∃ h ∈ positiveVS Hd S, σ0.transcript h = σ0.transcript h0 := ⟨h0, hh0, rfl⟩
      have hf'eq : f' (σ0.transcript h0) = f (σ0.transcript h0) := by simp only [f', if_pos hreach]
      rw [transcript_graft, hf'eq]
      by_cases hcl : closureOf (transcriptVS Hd (σ0.transcript h0)) x = true
      · exact closure_mono (fun p hp => List.mem_append_left _ hp) hcl
      · have hxS' : x ∈ S' (σ0.transcript h0) := Finset.mem_filter.2 ⟨hx, hcl⟩
        have hh0' : h0 ∈ positiveVS Hd (S' (σ0.transcript h0)) :=
          ⟨hh0.1, fun y hy => hh0.2 y (Finset.mem_filter.1 hy).1⟩
        have := (hf _ hreach).2 h0 hh0' x hxS'
        exact closure_mono (fun p hp => List.mem_append_right _ hp) this
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
    refine ⟨.leaf, by simp [Strategy.depth], ?_⟩
    intro h0 _ x hx
    simp [hS0] at hx

end ValiantModel.Dev.T46

namespace ValiantModel

theorem chk_theorem_4_6 :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ConceptSequence) (L : Learner) (mW : ℕ → ℝ → ℝ → ℕ),
      HasComplexity H L mW →
      ∀ d : ℕ, 1 ≤ d → ∃ qd : ℕ,
        (qd : ℝ) ≤
          (max (mW d (1 / 18) (1 / 3)) 1 : ℕ) * (C * ((d : ℝ) * ((vcDim (H d)).toNat : ℝ))) ∧
        ∀ S : Finset (Point d), S.Nonempty → (positiveVS (H d) S).Nonempty →
          (∃ σ : Strategy d, σ.depth ≤ qd ∧ IsWeakScheme (H d) S σ) ∧
          ∃ σS : Strategy d,
            σS.depth ≤ qd * (1 + ⌈Real.logb (3 / 2) (S.card : ℝ)⌉₊) ∧
            IsCompressionScheme (H d) S σS := by
  classical
  obtain ⟨C, hC, h47⟩ := theorem_4_7
  refine ⟨C, hC, fun H L mW hL d hd => ?_⟩
  have h47' := h47 H L mW hL d hd
  have hB : 0 ≤ ((max (mW d (1 / 18) (1 / 3)) 1 : ℕ) : ℝ) *
      (C * ((d : ℝ) * ((vcDim (H d)).toNat : ℝ))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  let w : Finset (Point d) → ℕ := fun S =>
    if h : S.Nonempty ∧ (positiveVS (H d) S).Nonempty then
      (Classical.choose (h47' S h.1 h.2)).depth else 0
  refine ⟨Finset.univ.sup w, ?_, ?_⟩
  · have : Finset.univ.sup w ≤ ⌊((max (mW d (1 / 18) (1 / 3)) 1 : ℕ) : ℝ) *
        (C * ((d : ℝ) * ((vcDim (H d)).toNat : ℝ)))⌋₊ := by
      refine Finset.sup_le fun S _ => ?_
      simp only [w]
      split_ifs with h
      · exact Nat.le_floor (Classical.choose_spec (h47' S h.1 h.2)).1
      · exact Nat.zero_le _
    exact (Nat.cast_le.2 this).trans (Nat.floor_le hB)
  · have hwS : ∀ S : Finset (Point d), S.Nonempty → (positiveVS (H d) S).Nonempty →
        ∃ σ : Strategy d, σ.depth ≤ Finset.univ.sup w ∧ IsWeakScheme (H d) S σ := by
      intro S hS hV
      refine ⟨Classical.choose (h47' S hS hV), ?_, (Classical.choose_spec (h47' S hS hV)).2⟩
      have := Finset.le_sup (f := w) (Finset.mem_univ S)
      simpa [w, hS, hV] using this
    intro S hS hV
    refine ⟨hwS S hS hV, ?_⟩
    obtain ⟨σ, hσ, hcs⟩ := Dev.T46.main (H d) _ hwS S.card S rfl hV
    refine ⟨σ, ?_, hcs⟩
    have : Dev.T46.G S.card = 1 + ⌈Real.logb (3 / 2) (S.card : ℝ)⌉₊ := by
      unfold Dev.T46.G
      rw [if_neg (Finset.card_pos.2 hS).ne']
    rwa [this] at hσ

end ValiantModel
end

theorem solution : type_of% @ValiantModel.chk_theorem_4_6 := @ValiantModel.chk_theorem_4_6
