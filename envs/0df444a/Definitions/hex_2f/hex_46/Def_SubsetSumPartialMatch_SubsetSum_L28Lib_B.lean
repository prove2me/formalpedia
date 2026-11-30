-- Prove2me | Definitions.hex_2f.hex_46.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_B
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:35:02.976916+00:00
-- url     : https://prove2.me/theorems/2f461391-0615-5a3c-9b2b-8e4ef48b0753
-- title:
--   L28 library B: generic loops over frames
-- statement:
--   Forward-chaining rules for the frame-view triples of library A (sequential composition from a known state, loops with iteration-dependent cost) and four reusable loops: a dot product of an input record with the instance vector, a base-3 code of a record prefix, an elementwise map $M[w][p+t] := (M[s][b+t]+\delta) \bmod 3$, and a pairwise sum $s_t = I[b_1+t]+I[b_2+t]$ written to a frame while accumulating $\sum_t s_t(s_t-1)$.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_5c.hex_b3.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_A


namespace SubsetSumPartialMatch.SubsetSum
namespace L28

section VTG
variable {K : ℕ} {low : ℕ → ℤ}

/-- Counted loop with an iteration-dependent cost `cB k`. -/
theorem VT_forG {rt rr r1 : ℕ} (hrt : rt < 100) (hrr : rr < 100) (hr1 : r1 < 100)
    (h12 : rt ≠ rr) (h13 : rt ≠ r1) (h23 : rr ≠ r1) {B : Block} (n Wt : ℕ)
    (I : St → ℕ → St → Prop) (cB : ℕ → ℝ) (hcB : ∀ k, 0 ≤ cB k)
    (hI : ∀ σ₀ k σ v w, I σ₀ k σ → I σ₀ k (vupd (vupd σ 1 rt v) 1 rr w))
    (hB : ∀ σ₀ k, k < n → VT K low B
      (fun σ => I σ₀ k σ ∧ σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1)
      (fun σ σ' => I σ₀ (k + 1) σ' ∧ σ' 1 rr = σ 1 rr ∧ σ' 1 rt = σ 1 rt ∧ σ' 1 r1 = 1)
      (fun _ => cB k)) :
    VT K low (vFor rt rr r1 B)
      (fun σ => I σ 0 σ ∧ σ 1 rr = n ∧ σ 1 r1 = 1 ∧ 0 ≤ σ 1 rt ∧
        wordLen (σ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
      (fun σ₀ σ => I σ₀ n σ ∧ σ 1 rr = 0 ∧ σ 1 rt = σ₀ 1 rt + n ∧ σ 1 r1 = 1)
      (fun _ => (∑ k ∈ Finset.range n, cB k) + n * oFor K Wt + 2 * oFor K Wt) := by
  have hPc : ∀ X, X ≤ 2 * Wt + 2 → (Pc K X : ℝ) ≤ Pc K (2 * Wt + 2) := fun X hX =>
    Nat.cast_le.mpr (Pc_mono hX)
  let I' : St → St → Prop := fun σ₀ σ => ∃ k ≤ n, I σ₀ k σ ∧ σ 1 rr = ((n - k : ℕ) : ℤ) ∧
    σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧ wordLen (σ₀ 1 rt + n) ≤ Wt ∧
      wordLen (n : ℤ) ≤ Wt
  let Φ : St → St → ℝ := fun _ σ => (∑ k ∈ Finset.Ico (n - (σ 1 rr).toNat) n, cB k) +
    (σ 1 rr).toNat * oFor K Wt + oFor K Wt
  let CB : St → St → ℝ := fun _ σ => cB (n - (σ 1 rr).toNat) + 20 * Pc K (2 * Wt + 2)
  have hw2 : wordLen (1 : ℤ) = 2 := wordLen_one
  have hinc : VT K low ((Block.straight (pAdd rt rt r1)).seq (Block.straight (pSub rr rr r1)))
      (fun σ => wordLen (σ 1 rt) ≤ Wt ∧ wordLen (σ 1 rr) ≤ Wt ∧ σ 1 r1 = 1)
      (fun σ σ'' => σ'' = vupd (vupd σ 1 rt (σ 1 rt + 1)) 1 rr (σ 1 rr - 1))
      (fun _ => 20 * Pc K (2 * Wt + 2)) := by
    have h := VT_seq ((VT_pAdd (K := K) (low := low) rt rt r1 hrt hrt hr1).strengthen
        (fun σ => wordLen (σ 1 rt) ≤ Wt ∧ wordLen (σ 1 rr) ≤ Wt ∧ σ 1 r1 = 1) (fun _ _ => trivial))
      (VT_pSub (K := K) (low := low) rr rr r1 hrr hrr hr1)
      (fun _ _ _ _ => trivial) (fun _ => 20 * Pc K (2 * Wt + 2)) ?_
    · refine h.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
      rintro σ σ'' ⟨h1, h2, h3⟩ ⟨σ', ⟨_, rfl⟩, rfl⟩
      simp only [vupd_apply, h3, and_self, if_true, if_false, true_and, h12, Ne.symm h12, h23,
        Ne.symm h23, and_false, h13, Ne.symm h13]
    · rintro σ σ' ⟨h1, h2, h3⟩ ⟨_, rfl⟩
      simp only [vupd_apply, h3, and_self, if_true, if_false, true_and, h12, Ne.symm h12, h23,
        Ne.symm h23, and_false, h13, Ne.symm h13]
      rw [hw2]
      have := hPc (wordLen (σ 1 rt) + 2) (by omega)
      have := hPc (wordLen (σ 1 rr) + 2) (by omega)
      push_cast
      linarith
  have hks : ∀ σ₀ k, k < n → VT K low (B.seq ((Block.straight (pAdd rt rt r1)).seq
      (Block.straight (pSub rr rr r1))))
      (fun σ => k < n ∧ I σ₀ k σ ∧
        σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧
        wordLen (σ₀ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
      (fun σ σ' => I' σ₀ σ' ∧ (σ' 1 rr).toNat < (σ 1 rr).toNat ∧
        CB σ₀ σ + ovh K rr σ + ovh K rr σ' + Φ σ₀ σ' ≤ Φ σ₀ σ)
      (fun _ => cB k + 20 * Pc K (2 * Wt + 2)) := by
    intro σ₀ k hk
    have hs := VT_seq ((hB σ₀ k hk).strengthen (fun σ => k < n ∧ I σ₀ k σ ∧
        σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧
        wordLen (σ₀ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
        (fun σ ⟨_, a, b, c, d, _⟩ => ⟨a, b, c, d⟩)) hinc ?_
      (fun _ => cB k + 20 * Pc K (2 * Wt + 2)) (fun _ _ _ _ => le_rfl)
    · refine (VT.conseq hs (fun σ h => h) ?_ (fun _ _ => le_rfl))
      rintro σ σ'' _ ⟨σ', ⟨⟨hk', hIk, hrr', hrt', hr1', h0, hW, hWn⟩, hI', e1, e2, e3⟩, rfl⟩
      refine ⟨⟨k + 1, by omega, hI _ _ _ _ _ hI', ?_, ?_, ?_, h0, hW, hWn⟩, ?_, ?_⟩
      · simp only [vupd_apply, and_self, if_true, e1, hrr']; push_cast; omega
      · simp only [vupd_apply, and_self, if_true, h12, and_false, if_false, e2, hrt']
        push_cast; ring
      · simp only [vupd_apply, h23, Ne.symm h23, h13, Ne.symm h13, and_false, if_false, e3]
        try exact hr1'
      · simp only [vupd_apply, and_self, if_true, e1, hrr']; try omega
      · simp only [Φ, CB, ovh, vupd_apply, and_self, if_true, e1, hrr']
        have e4 : (((n - k : ℕ) : ℤ) - 1).toNat = n - k - 1 := by omega
        have e5 : (((n - k : ℕ) : ℤ)).toNat = n - k := by omega
        rw [e4, e5]
        have e6 : n - (n - k) = k := by omega
        have e7 : n - (n - k - 1) = k + 1 := by omega
        rw [e6, e7, Finset.sum_eq_sum_Ico_succ_bot hk]
        have hnk : ((n - k : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + 1 := by
          rw [show n - k = (n - k - 1) + 1 by omega]; push_cast; ring
        rw [hnk]
        have w1 : wordLen (((n - k : ℕ) : ℤ)) ≤ Wt :=
          le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; try omega)) hWn
        have w2 : wordLen (((n - k : ℕ) : ℤ) - 1) ≤ Wt :=
          le_trans (wordLen_mono (by omega)) hWn
        have := hPc _ (show wordLen (((n - k : ℕ) : ℤ)) ≤ 2 * Wt + 2 by omega)
        have := hPc _ (show wordLen (((n - k : ℕ) : ℤ) - 1) ≤ 2 * Wt + 2 by omega)
        simp only [oFor]
        nlinarith
    · rintro σ σ' ⟨hk', hIk, hrr', hrt', hr1', h0, hW, hWn⟩ ⟨_, _, e1, e2, e3⟩
      refine ⟨?_, ?_, e3⟩
      · rw [e2, hrt']
        exact le_trans (wordLen_mono (by omega)) hW
      · rw [e1, hrr']
        exact le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; try omega)) hWn
  have hbody : ∀ σ₀, VT K low (B.seq ((Block.straight (pAdd rt rt r1)).seq
      (Block.straight (pSub rr rr r1))))
      (fun σ => I' σ₀ σ ∧ 0 < σ 1 rr)
      (fun σ σ' => I' σ₀ σ' ∧ (σ' 1 rr).toNat < (σ 1 rr).toNat ∧
        CB σ₀ σ + ovh K rr σ + ovh K rr σ' + Φ σ₀ σ' ≤ Φ σ₀ σ)
      (CB σ₀) := by
    intro σ₀
    have hks' : ∀ k, VT K low (B.seq ((Block.straight (pAdd rt rt r1)).seq
        (Block.straight (pSub rr rr r1))))
        (fun σ => k < n ∧ I σ₀ k σ ∧
          σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧
          wordLen (σ₀ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
        (fun σ σ' => I' σ₀ σ' ∧ (σ' 1 rr).toNat < (σ 1 rr).toNat ∧
          CB σ₀ σ + ovh K rr σ + ovh K rr σ' + Φ σ₀ σ' ≤ Φ σ₀ σ)
        (CB σ₀) := by
      intro k
      by_cases hk : k < n
      · refine (hks σ₀ k hk).conseq (fun _ h => h) (fun _ _ _ h => h) ?_
        rintro σ ⟨_, _, hrr', _⟩
        simp only [CB, hrr', Int.toNat_natCast]
        rw [show n - (n - k) = k by omega]
      · intro Pr b hP c hpc ⟨_, hk', _⟩; exact absurd hk' hk
    refine VT.conseq (VT_exists hks') ?_ (fun _ _ _ h => h) (fun _ _ => le_rfl)
    rintro σ ⟨⟨k, hk, hI, hrr', hrt', hr1', h0, hW, hWn⟩, hpos⟩
    exact ⟨k, by omega, hI, hrr', hrt', hr1', h0, hW, hWn⟩
  have hw := VT_while (K := K) (low := low) hrr I' (fun _ σ => (σ 1 rr).toNat) Φ
    CB hbody ?_
  · refine hw.conseq ?_ ?_ ?_
    · rintro σ ⟨hI0, hn, h1, h0, hW, hWn⟩
      exact ⟨0, by omega, hI0, by simpa using hn, by simp, h1, h0, hW, hWn⟩
    · rintro σ₀ σ _ ⟨⟨k, hk, hIk, hrr', hrt', hr1', _⟩, hneg⟩
      have : k = n := by omega
      subst this
      exact ⟨hIk, by rw [hrr']; simp, hrt', hr1'⟩
    · rintro σ ⟨hI0, hn, h1, h0, hW, hWn⟩
      simp only [Φ, ovh, hn, Int.toNat_natCast, Nat.sub_self, ← Finset.range_eq_Ico]
      have := hPc _ (show wordLen ((n : ℕ) : ℤ) ≤ 2 * Wt + 2 by omega)
      simp only [oFor]
      nlinarith
  · rintro σ₀ σ ⟨k, hk, hIk, hrr', _⟩ hneg
    simp only [Φ, ovh]
    have : σ 1 rr = 0 := by omega
    rw [this]
    have := hPc 1 (by omega)
    simp only [oFor, Int.toNat_zero, wordLen_zero, Nat.cast_zero, zero_mul, zero_add,
      Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]
    have : (0 : ℝ) ≤ Pc K (2 * Wt + 2) := by positivity
    linarith

/-- Sequential composition where the second triple may depend on the initial state. -/
theorem VT_bind {B₁ B₂ : Block} {P : St → Prop} {Q₁ Q : St → St → Prop} {C₁ C₂ : St → ℝ}
    (h₁ : VT K low B₁ P Q₁ C₁)
    (h₂ : ∀ σ₀, P σ₀ → VT K low B₂ (fun σ => Q₁ σ₀ σ) (fun _ σ' => Q σ₀ σ') (fun _ => C₂ σ₀)) :
    VT K low (B₁.seq B₂) P Q (fun σ => C₁ σ + C₂ σ) := by
  intro Pr b hP c hc ⟨hctx, hp⟩
  obtain ⟨c₁, hc₁, hr₁, hctx1, hq1, hcost1⟩ := h₁ Pr b hP.seq_left c hc ⟨hctx, hp⟩
  obtain ⟨c₂, hc₂, hr₂, hctx2, hq2, hcost2⟩ :=
    h₂ _ hp Pr (b + B₁.len) hP.seq_right c₁ hc₁ ⟨hctx1, hq1⟩
  refine ⟨c₂, hc₂, hr₁.trans ?_, hctx2, hq2, by linarith⟩
  simpa [Block.seq, add_assoc] using hr₂

/-- `VT_bind` with constant costs. -/
theorem VT_bindc {B₁ B₂ : Block} {P : St → Prop} {Q₁ Q : St → St → Prop} {c₁ c₂ : ℝ}
    (h₁ : VT K low B₁ P Q₁ (fun _ => c₁))
    (h₂ : ∀ σ₀, P σ₀ → VT K low B₂ (fun σ => Q₁ σ₀ σ) (fun _ σ' => Q σ₀ σ') (fun _ => c₂)) :
    VT K low (B₁.seq B₂) P Q (fun _ => c₁ + c₂) :=
  VT_bind (C₂ := fun _ => c₂) h₁ h₂

/-- Weakening of the cost to a larger constant. -/
theorem VT.costc {B : Block} {P : St → Prop} {Q : St → St → Prop} {c c' : ℝ}
    (h : VT K low B P Q (fun _ => c)) (hc : c ≤ c') : VT K low B P Q (fun _ => c') :=
  h.conseq (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => hc)

/-- Precondition weakening with a post in terms of the old pre. -/
theorem VT.pre {B : Block} {P P' : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : VT K low B P Q C) (hP : ∀ σ, P' σ → P σ) : VT K low B P' Q C :=
  h.conseq hP (fun _ _ _ h => h) (fun _ _ => le_rfl)

/-- A triple may be proved one initial state at a time. -/
theorem VT_pt {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : ∀ σ₀, P σ₀ → VT K low B (fun σ => σ = σ₀) (fun _ σ' => Q σ₀ σ') (fun _ => C σ₀)) :
    VT K low B P Q C := by
  intro Pr b hP c hc ⟨hctx, hp⟩
  exact h _ hp Pr b hP c hc ⟨hctx, rfl⟩

/-- Conditional with constant branch costs. -/
theorem VT_iteC (Wb : ℕ) {r : ℕ} (hr : r < 100) {B₁ B₂ : Block} {P : St → Prop}
    {Q : St → St → Prop} {c : ℝ}
    (h₁ : VT K low B₁ (fun σ => P σ ∧ 0 < σ 1 r) Q (fun _ => c))
    (h₂ : VT K low B₂ (fun σ => P σ ∧ σ 1 r ≤ 0) Q (fun _ => c))
    (hw : ∀ σ, P σ → wordLen (σ 1 r) ≤ Wb) :
    VT K low (vIte r B₁ B₂) P Q (fun _ => U K Wb + c) := by
  refine (VT_ite hr h₁ h₂ (fun σ h1 h2 => ⟨h1, h2⟩) (fun σ h1 h2 => ⟨h1, h2⟩)).conseq
    (fun _ h => h) ?_ ?_
  · rintro σ σ' _ (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro σ hp
    have h5 : (5 * Pc K (wordLen (σ 1 r)) : ℝ) ≤ U K Wb := by
      exact_mod_cast Pc_le_U (K := K) (by have := hw σ hp; omega) 5 (by norm_num)
    split_ifs <;> linarith

/-- Specialize a triple to one known initial state. -/
theorem VT_from {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : VT K low B P Q C) (σ₁ : St) (hp : P σ₁) :
    VT K low B (fun σ => σ = σ₁) (fun _ σ' => Q σ₁ σ') (fun _ => C σ₁) :=
  h.conseq (fun σ e => e ▸ hp) (fun σ σ' e hq => e ▸ hq) (fun σ e => e ▸ le_rfl)

/-- Continuation step: run `B` from any state `σ₁` satisfying `R`, with a uniform cost. -/
theorem VT_cont {B : Block} {R : St → Prop} {Q : St → Prop} {c : ℝ}
    (h : ∀ σ₁, R σ₁ → VT K low B (fun σ => σ = σ₁) (fun _ σ' => Q σ') (fun _ => c)) :
    VT K low B R (fun _ σ' => Q σ') (fun _ => c) :=
  VT_pt (C := fun _ => c) h

/-! ### Forward (big-step) chaining from a known state -/

theorem VT_stepG {B₁ B₂ : Block} {P₁ : St → Prop} {Q₁ : St → St → Prop} {Q : St → Prop}
    {c₁ c₂ : ℝ} {σ₁ : St} (h₁ : VT K low B₁ P₁ Q₁ (fun _ => c₁)) (hp : P₁ σ₁)
    (h₂ : ∀ σ, Q₁ σ₁ σ → VT K low B₂ (fun σ' => σ' = σ) (fun _ σ' => Q σ') (fun _ => c₂)) :
    VT K low (B₁.seq B₂) (fun σ => σ = σ₁) (fun _ σ' => Q σ') (fun _ => c₁ + c₂) :=
  VT_bindc (VT_from h₁ σ₁ hp) (fun σ₀ e => by
    subst e; exact VT_cont (R := fun σ => Q₁ σ₀ σ) (fun σ hσ => h₂ σ hσ))

theorem VT_step {B₁ B₂ : Block} {P₁ : St → Prop} {F : St → St} {Q : St → Prop}
    {c₁ c₂ : ℝ} {σ₁ : St} (h₁ : VT K low B₁ P₁ (fun σ σ' => σ' = F σ) (fun _ => c₁)) (hp : P₁ σ₁)
    (h₂ : VT K low B₂ (fun σ' => σ' = F σ₁) (fun _ σ' => Q σ') (fun _ => c₂)) :
    VT K low (B₁.seq B₂) (fun σ => σ = σ₁) (fun _ σ' => Q σ') (fun _ => c₁ + c₂) :=
  VT_stepG h₁ hp (fun σ e => by subst e; exact h₂)

theorem VT_last {B : Block} {P₁ : St → Prop} {Q₁ : St → St → Prop} {Q : St → Prop}
    {c : ℝ} {σ₁ : St} (h : VT K low B P₁ Q₁ (fun _ => c)) (hp : P₁ σ₁)
    (hq : ∀ σ', Q₁ σ₁ σ' → Q σ') :
    VT K low B (fun σ => σ = σ₁) (fun _ σ' => Q σ') (fun _ => c) :=
  (VT_from h σ₁ hp).conseq (fun _ h => h) (fun _ _ _ h => hq _ h) (fun _ _ => le_rfl)

theorem VT_done {σ₁ : St} {Q : St → Prop} (hq : Q σ₁) :
    VT K low Block.skip (fun σ => σ = σ₁) (fun _ σ' => Q σ') (fun _ => 0) :=
  VT_skip.conseq (fun _ _ => trivial) (fun σ σ' e e' => by rw [e', e]; exact hq) (fun _ _ => le_rfl)

end VTG

end L28
end SubsetSumPartialMatch.SubsetSum


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

/-! ## Agreement outside a set of registers -/

def Agr (σ₀ σ : St) (E : List ℕ) : Prop := ∀ t i, (t = 1 → i ∉ E) → σ t i = σ₀ t i

theorem Agr.refl (σ : St) (E : List ℕ) : Agr σ σ E := fun _ _ _ => rfl

theorem Agr.upd {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) {r : ℕ} (hr : r ∈ E) (v : ℤ) :
    Agr σ₀ (vupd σ 1 r v) E := by
  intro t i hti
  rw [vupd_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'; exact absurd hr (hti rfl)
  · exact h t i hti

theorem Agr.trans {σ₀ σ σ' : St} {E : List ℕ} (h : Agr σ₀ σ E) (h' : Agr σ σ' E) :
    Agr σ₀ σ' E := fun t i hti => (h' t i hti).trans (h t i hti)

theorem Agr.reg {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) {r : ℕ} (hr : r ∉ E) :
    σ 1 r = σ₀ 1 r := h 1 r (fun _ => hr)

theorem Agr.frame {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) {t : ℕ} (ht : t ≠ 1) (i : ℕ) :
    σ t i = σ₀ t i := h t i (fun e => absurd e ht)

@[simp] theorem toNat_lit0 : (0 : ℤ).toNat = 0 := rfl
@[simp] theorem toNat_lit1 : (1 : ℤ).toNat = 1 := rfl
@[simp] theorem toNat_lit2 : (2 : ℤ).toNat = 2 := rfl
@[simp] theorem toNat_lit3 : (3 : ℤ).toNat = 3 := rfl
@[simp] theorem toNat_lit4 : (4 : ℤ).toNat = 4 := rfl
@[simp] theorem toNat_lit5 : (5 : ℤ).toNat = 5 := rfl
@[simp] theorem toNat_lit6 : (6 : ℤ).toNat = 6 := rfl
@[simp] theorem toNat_cast_add (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

theorem Agr.mono {σ₀ σ : St} {E E' : List ℕ} (h : Agr σ₀ σ E) (hE : ∀ x ∈ E, x ∈ E') :
    Agr σ₀ σ E' := fun t i hti => h t i (fun e hi => hti e (hE _ hi))

theorem VT.assume {K : ℕ} {low : ℕ → ℤ} {B : Block} {A : Prop} {P : St → Prop}
    {Q : St → St → Prop} {C : St → ℝ} (h : A → VT K low B P Q C) :
    VT K low B (fun σ => A ∧ P σ) Q C := by
  intro Pr b hP c hpc ⟨hc, ha, hp⟩
  exact h ha Pr b hP c hpc ⟨hc, hp⟩

/-! ## Register map (tag 1) -/
-- constants
abbrev rONE := 10
abbrev rTI := 11      -- 2 (input tag)
abbrev rTHREE := 12   -- 3
-- inner loop counter
abbrev rT := 36
abbrev rTR := 37
-- dot loop
abbrev rACC := 40
abbrev rX := 41
abbrev rY := 42
abbrev rA := 43
abbrev rBASE := 44
abbrev rBASE2 := 45
abbrev rCODE := 46
abbrev rPW := 47
abbrev rDELTA := 48
abbrev rCT := 49
abbrev rCB := 50
abbrev rWT := 51
abbrev rWP := 52

abbrev S1 (l : List Instr) : Block := Block.straight l

/-! ## Dot loop: `ACC += Σ_{t<n} I[BASE+t] · I[3+t]` -/

def dotBody : Block :=
  (((((S1 (pAdd rA rBASE rT)).seq (S1 (pRd rX rTI rA))).seq (S1 (pAdd rA rBASE2 rT))).seq
    (S1 (pRd rY rTI rA))).seq (S1 (pMul rX rX rY))).seq (S1 (pAdd rACC rACC rX))

def dotLoop : Block := vFor rT rTR rONE dotBody

section Dot
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_dotBody (b b2 k X Y : ℤ) (hb2 : 0 ≤ b2) :
    VT K low dotBody
      (fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE2 = b2 ∧ σ 1 rBASE = b ∧ σ 1 rT = k ∧ 0 ≤ b ∧ 0 ≤ k ∧
        2 < K ∧ σ 2 (b + k).toNat = X ∧ σ 2 (b2 + k).toNat = Y ∧
        wordLen b ≤ Wb ∧ wordLen k ≤ Wb ∧ wordLen (b + k) ≤ Wb ∧ wordLen (b2 + k) ≤ Wb ∧
        wordLen (2 : ℤ) ≤ Wb ∧ wordLen X ≤ Wb ∧ wordLen Y ≤ Wb ∧
        wordLen (X * Y) ≤ Wb ∧ wordLen (σ 1 rACC) ≤ Wb ∧ wordLen b2 ≤ Wb)
      (fun σ σ' => Agr σ σ' [rA, rX, rY, rACC] ∧ σ' 1 rACC = σ 1 rACC + X * Y)
      (fun _ => 6 * U K Wb) := by
  have h1 := (VT_add (K := K) (low := low) Wb rA rBASE rT (by norm_num) (by norm_num)
    (by norm_num)).conseq (P' := fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE2 = b2 ∧ σ 1 rBASE = b ∧
        σ 1 rT = k ∧ 0 ≤ b ∧ 0 ≤ k ∧
        2 < K ∧ σ 2 (b + k).toNat = X ∧ σ 2 (b2 + k).toNat = Y ∧
        wordLen b ≤ Wb ∧ wordLen k ≤ Wb ∧ wordLen (b + k) ≤ Wb ∧ wordLen (b2 + k) ≤ Wb ∧
        wordLen (2 : ℤ) ≤ Wb ∧ wordLen X ≤ Wb ∧ wordLen Y ≤ Wb ∧
        wordLen (X * Y) ≤ Wb ∧ wordLen (σ 1 rACC) ≤ Wb ∧ wordLen b2 ≤ Wb)
    (fun σ h => by obtain ⟨_, _, e1, e2, _, _, _, _, _, w1, w2, _⟩ := h; rw [e1, e2]; exact ⟨w1, w2⟩)
    (fun _ _ _ h => h) (fun _ _ => le_rfl)
  have h := VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF h1
    (VT_rd (K := K) (low := low) Wb rX rTI rA (by norm_num) (by norm_num) (by norm_num)) ?m1)
    (VT_add (K := K) (low := low) Wb rA rBASE2 rT (by norm_num) (by norm_num) (by norm_num)) ?m2)
    (VT_rd (K := K) (low := low) Wb rY rTI rA (by norm_num) (by norm_num) (by norm_num)) ?m3)
    (VT_mul (K := K) (low := low) Wb rX rX rY (by norm_num) (by norm_num) (by norm_num)) ?m4)
    (VT_add (K := K) (low := low) Wb rACC rACC rX (by norm_num) (by norm_num) (by norm_num)) ?m5
  · refine h.conseq (C' := fun _ => 6 * U K Wb) (fun _ h => h) ?_ (fun _ _ => by linarith)
    rintro σ σ' ⟨h2, h3, e1, e2, hb, hk, hK, eX, eY, w1, w2, w3, w4, w5, w7, w8, w9, w10, w11⟩ rfl
    refine ⟨?_, ?_⟩
    · repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
    · norm_num [vupd_apply, e1, e2, h2, h3, eX, eY]
  all_goals (
    rintro σ ⟨h2, h3, e1, e2, hb, hk, hK, eX, eY, w1, w2, w3, w4, w5, w7, w8, w9, w10, w11⟩
    norm_num [vupd_apply, e1, e2, h2, h3, eX, eY]
    try rw [h3]
    (try and_intros) <;> first | assumption | omega)

theorem VT_dotLoop (b b2 : ℤ) (n : ℕ) (hb : 0 ≤ b) (hb2 : 0 ≤ b2) :
    VT K low dotLoop
      (fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE2 = b2 ∧ σ 1 rBASE = b ∧ σ 1 rT = 0 ∧ σ 1 rTR = n ∧
        σ 1 rONE = 1 ∧ 2 < K ∧ wordLen (n : ℤ) ≤ Wb ∧ wordLen b ≤ Wb ∧ wordLen b2 ≤ Wb ∧
        wordLen (2 : ℤ) ≤ Wb ∧
        (∀ t : ℕ, t ≤ n → wordLen (b + t) ≤ Wb ∧ wordLen (b2 + (t : ℤ)) ≤ Wb ∧
          wordLen (σ 1 rACC + ∑ u ∈ Finset.range t,
            σ 2 (b + u).toNat * σ 2 (b2 + (u : ℤ)).toNat) ≤ Wb) ∧
        (∀ t : ℕ, t < n → wordLen (σ 2 (b + t).toNat) ≤ Wb ∧ wordLen (σ 2 (b2 + (t : ℤ)).toNat) ≤ Wb ∧
          wordLen (σ 2 (b + t).toNat * σ 2 (b2 + (t : ℤ)).toNat) ≤ Wb))
      (fun σ σ' => Agr σ σ' [rA, rX, rY, rACC, rT, rTR] ∧
        σ' 1 rACC = σ 1 rACC + ∑ u ∈ Finset.range n, σ 2 (b + u).toNat * σ 2 (b2 + (u : ℤ)).toNat)
      (fun _ => n * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  let E := [rA, rX, rY, rACC, rT, rTR]
  let Pre : St → Prop := fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE2 = b2 ∧ σ 1 rBASE = b ∧ σ 1 rT = 0 ∧
    σ 1 rTR = n ∧ σ 1 rONE = 1 ∧ 2 < K ∧ wordLen (n : ℤ) ≤ Wb ∧ wordLen b ≤ Wb ∧ wordLen b2 ≤ Wb ∧
    wordLen (2 : ℤ) ≤ Wb ∧
    (∀ t : ℕ, t ≤ n → wordLen (b + t) ≤ Wb ∧ wordLen (b2 + (t : ℤ)) ≤ Wb ∧
      wordLen (σ 1 rACC + ∑ u ∈ Finset.range t,
        σ 2 (b + u).toNat * σ 2 (b2 + (u : ℤ)).toNat) ≤ Wb) ∧
    (∀ t : ℕ, t < n → wordLen (σ 2 (b + t).toNat) ≤ Wb ∧ wordLen (σ 2 (b2 + (t : ℤ)).toNat) ≤ Wb ∧
      wordLen (σ 2 (b + t).toNat * σ 2 (b2 + (t : ℤ)).toNat) ≤ Wb)
  let I : St → ℕ → St → Prop := fun σ₀ k σ => Pre σ₀ ∧ Agr σ₀ σ E ∧
    σ 1 rACC = σ₀ 1 rACC + ∑ u ∈ Finset.range k, σ₀ 2 (b + u).toNat * σ₀ 2 (b2 + (u : ℤ)).toNat
  have hfor := VT_for (K := K) (low := low) (rt := rT) (rr := rTR) (r1 := rONE) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B := dotBody) n Wb I
    (6 * U K Wb) (by have := U_nonneg (K := K) Wb; linarith) ?hI ?hB
  case hI =>
    rintro σ₀ k σ v w ⟨hp, ha, hacc⟩
    refine ⟨hp, (ha.upd (by simp [E]) v).upd (by simp [E]) w, ?_⟩
    rw [← hacc]; simp [vupd_apply]
  case hB =>
    intro σ₀ k hk
    refine VT.conseq (VT.assume (A := Pre σ₀) (P := fun σ => Agr σ₀ σ E ∧
        σ 1 rACC = σ₀ 1 rACC + ∑ u ∈ Finset.range k,
          σ₀ 2 (b + u).toNat * σ₀ 2 (b2 + (u : ℤ)).toNat ∧
        σ 1 rTR = ((n - k : ℕ) : ℤ) ∧ σ 1 rT = σ₀ 1 rT + k ∧ σ 1 rONE = 1) (fun hpre => ?_))
      (fun σ ⟨⟨hp, ha, hacc⟩, h1, h2, h3⟩ => ⟨hp, ha, hacc, h1, h2, h3⟩)
      (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q9', q10, q12, q13⟩ := hpre
    obtain ⟨c1, c2, c3⟩ := q12 k hk.le
    obtain ⟨d1, d2, d3⟩ := q13 k hk
    refine (VT_dotBody (K := K) (low := low) Wb b b2 k (σ₀ 2 (b + k).toNat)
      (σ₀ 2 (b2 + (k : ℤ)).toNat) hb2).conseq ?_ ?_ (fun _ _ => le_rfl)
    · rintro σ ⟨ha, hacc, h1, h2, h3⟩
      have r1 : σ 1 rTI = 2 := by rw [ha.reg (by simp [E])]; exact q1
      have r2 : σ 1 rBASE2 = b2 := by rw [ha.reg (by simp [E])]; exact q2
      have r3 : σ 1 rBASE = b := by rw [ha.reg (by simp [E])]; exact q3
      have f2 : σ 2 = σ₀ 2 := funext fun i => ha.frame (by norm_num) i
      rw [q4] at h2
      refine ⟨r1, r2, r3, by rw [h2]; ring, hb, by positivity, q7, by rw [f2], by rw [f2],
        q9, ?_, c1, c2, q10, d1, d2, d3, ?_, q9'⟩
      · exact le_trans (wordLen_mono (by simp; omega)) q8
      · rw [hacc]; exact c3
    · rintro σ σ' ⟨ha, hacc, h1, h2, h3⟩ ⟨ha', hacc'⟩
      have f2 : σ 2 = σ₀ 2 := funext fun i => ha.frame (by norm_num) i
      refine ⟨⟨hpre, ha.trans (ha'.mono (by simp [E])), ?_⟩, ?_, ?_, ?_⟩
      · rw [hacc', hacc, Finset.sum_range_succ]; ring
      · rw [ha'.reg (by simp)]
      · rw [ha'.reg (by simp)]
      · rw [ha'.reg (by simp)]; exact h3
  refine hfor.conseq ?_ ?_ (fun _ _ => le_rfl)
  · intro σ hp
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q9', q10, q12, q13⟩ := hp
    refine ⟨⟨hp, Agr.refl _ _, by simp⟩, q5, q6, by rw [q4], ?_, q8⟩
    rw [q4]; simpa using q8
  · rintro σ σ' _ ⟨⟨_, ha, hacc⟩, _⟩
    exact ⟨ha, hacc⟩

end Dot


/-! ## Code loop: `CODE += ((M[CT][CB+t] + DELTA) % 3) · PW; PW *= 3` -/

def codeBody : Block :=
  ((((((S1 (pAdd rA rCB rT)).seq (S1 (pRd rX rCT rA))).seq (S1 (pAdd rX rX rDELTA))).seq
    (S1 (pMod rX rX rTHREE))).seq (S1 (pMul rX rX rPW))).seq (S1 (pAdd rCODE rCODE rX))).seq
    (S1 (pMul rPW rPW rTHREE))

def codeLoop : Block := vFor rT rTR rONE codeBody

/-- The base-3 digit of a word. -/
def dig (x δ : ℤ) : ℤ := (x + δ) % 3

section Code
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_codeBody (ct cb k δ X P : ℤ) :
    VT K low codeBody
      (fun σ => σ 1 rCT = ct ∧ σ 1 rCB = cb ∧ σ 1 rT = k ∧ σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧
        σ 1 rPW = P ∧ 2 ≤ ct ∧ ct < K ∧ 0 ≤ cb + k ∧ σ ct.toNat (cb + k).toNat = X ∧
        wordLen ct ≤ Wb ∧ wordLen cb ≤ Wb ∧ wordLen k ≤ Wb ∧ wordLen (cb + k) ≤ Wb ∧
        wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧ wordLen X ≤ Wb ∧ wordLen (X + δ) ≤ Wb ∧
        wordLen (dig X δ) ≤ Wb ∧ wordLen P ≤ Wb ∧ wordLen (dig X δ * P) ≤ Wb ∧
        wordLen (σ 1 rCODE) ≤ Wb ∧ wordLen (P * 3) ≤ Wb)
      (fun σ σ' => Agr σ σ' [rA, rX, rCODE, rPW] ∧ σ' 1 rCODE = σ 1 rCODE + dig X δ * P ∧
        σ' 1 rPW = P * 3)
      (fun _ => 7 * U K Wb) := by
  have h1 := (VT_add (K := K) (low := low) Wb rA rCB rT (by norm_num) (by norm_num)
    (by norm_num)).conseq (P' := fun σ => σ 1 rCT = ct ∧ σ 1 rCB = cb ∧ σ 1 rT = k ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧
        σ 1 rPW = P ∧ 2 ≤ ct ∧ ct < K ∧ 0 ≤ cb + k ∧ σ ct.toNat (cb + k).toNat = X ∧
        wordLen ct ≤ Wb ∧ wordLen cb ≤ Wb ∧ wordLen k ≤ Wb ∧ wordLen (cb + k) ≤ Wb ∧
        wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧ wordLen X ≤ Wb ∧ wordLen (X + δ) ≤ Wb ∧
        wordLen (dig X δ) ≤ Wb ∧ wordLen P ≤ Wb ∧ wordLen (dig X δ * P) ≤ Wb ∧
        wordLen (σ 1 rCODE) ≤ Wb ∧ wordLen (P * 3) ≤ Wb)
    (fun σ h => by
      obtain ⟨_, e1, e2, _, _, _, _, _, _, _, _, w1, w2, _⟩ := h; rw [e1, e2]; exact ⟨w1, w2⟩)
    (fun _ _ _ h => h) (fun _ _ => le_rfl)
  have h := VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF h1
    (VT_rd (K := K) (low := low) Wb rX rCT rA (by norm_num) (by norm_num) (by norm_num)) ?m1)
    (VT_add (K := K) (low := low) Wb rX rX rDELTA (by norm_num) (by norm_num) (by norm_num)) ?m2)
    (VT_mod (K := K) (low := low) Wb rX rX rTHREE (by norm_num) (by norm_num) (by norm_num)) ?m3)
    (VT_mul (K := K) (low := low) Wb rX rX rPW (by norm_num) (by norm_num) (by norm_num)) ?m4)
    (VT_add (K := K) (low := low) Wb rCODE rCODE rX (by norm_num) (by norm_num) (by norm_num)) ?m5)
    (VT_mul (K := K) (low := low) Wb rPW rPW rTHREE (by norm_num) (by norm_num) (by norm_num)) ?m6
  · refine h.conseq (C' := fun _ => 7 * U K Wb) (fun _ h => h) ?_ (fun _ _ => by linarith)
    rintro σ σ' ⟨e0, e1, e2, e3, e4, e5, h0, hK, hck, eX, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
      w11, w12, w13⟩ rfl
    have hc1 : ct.toNat ≠ 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
    · norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, eX, dig, hc1]
    · norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, eX, dig, hc1]
  all_goals (
    rintro σ ⟨e0, e1, e2, e3, e4, e5, h0, hK, hck, eX, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10,
      w11, w12, w13⟩
    have hc1 : ct.toNat ≠ 1 := by omega
    norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, eX, hc1]
    (try simp only [dig] at w9 w11)
    (try and_intros) <;> first | assumption | omega)

theorem VT_codeLoop (ct cb m : ℕ) (δ : ℤ) :
    VT K low codeLoop
      (fun σ => σ 1 rCT = ct ∧ σ 1 rCB = cb ∧ σ 1 rT = 0 ∧ σ 1 rTR = m ∧ σ 1 rONE = 1 ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧ 2 ≤ ct ∧ ct < K ∧
        wordLen (ct : ℤ) ≤ Wb ∧ wordLen (cb : ℤ) ≤ Wb ∧ wordLen (m : ℤ) ≤ Wb ∧
        wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧
        (∀ t ≤ m, wordLen ((cb + t : ℕ) : ℤ) ≤ Wb ∧ wordLen (σ 1 rPW * 3 ^ t) ≤ Wb ∧
          wordLen (σ 1 rCODE + ∑ u ∈ Finset.range t, dig (σ ct (cb + u)) δ * (σ 1 rPW * 3 ^ u))
            ≤ Wb) ∧
        (∀ t < m, wordLen (σ ct (cb + t)) ≤ Wb ∧ wordLen (σ ct (cb + t) + δ) ≤ Wb ∧
          wordLen (dig (σ ct (cb + t)) δ) ≤ Wb ∧
          wordLen (dig (σ ct (cb + t)) δ * (σ 1 rPW * 3 ^ t)) ≤ Wb))
      (fun σ σ' => Agr σ σ' [rA, rX, rCODE, rPW, rT, rTR] ∧
        σ' 1 rCODE = σ 1 rCODE + ∑ u ∈ Finset.range m, dig (σ ct (cb + u)) δ * (σ 1 rPW * 3 ^ u) ∧
        σ' 1 rPW = σ 1 rPW * 3 ^ m)
      (fun _ => m * (7 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  let E := [rA, rX, rCODE, rPW, rT, rTR]
  let Pre : St → Prop := fun σ => σ 1 rCT = ct ∧ σ 1 rCB = cb ∧ σ 1 rT = 0 ∧ σ 1 rTR = m ∧
        σ 1 rONE = 1 ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧ 2 ≤ ct ∧ ct < K ∧
        wordLen (ct : ℤ) ≤ Wb ∧ wordLen (cb : ℤ) ≤ Wb ∧ wordLen (m : ℤ) ≤ Wb ∧
        wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧
        (∀ t ≤ m, wordLen ((cb + t : ℕ) : ℤ) ≤ Wb ∧ wordLen (σ 1 rPW * 3 ^ t) ≤ Wb ∧
          wordLen (σ 1 rCODE + ∑ u ∈ Finset.range t, dig (σ ct (cb + u)) δ * (σ 1 rPW * 3 ^ u))
            ≤ Wb) ∧
        (∀ t < m, wordLen (σ ct (cb + t)) ≤ Wb ∧ wordLen (σ ct (cb + t) + δ) ≤ Wb ∧
          wordLen (dig (σ ct (cb + t)) δ) ≤ Wb ∧
          wordLen (dig (σ ct (cb + t)) δ * (σ 1 rPW * 3 ^ t)) ≤ Wb)
  let I : St → ℕ → St → Prop := fun σ₀ k σ => Pre σ₀ ∧ Agr σ₀ σ E ∧
    σ 1 rCODE = σ₀ 1 rCODE + ∑ u ∈ Finset.range k, dig (σ₀ ct (cb + u)) δ * (σ₀ 1 rPW * 3 ^ u) ∧
    σ 1 rPW = σ₀ 1 rPW * 3 ^ k
  have hfor := VT_for (K := K) (low := low) (rt := rT) (rr := rTR) (r1 := rONE) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B := codeBody) m Wb I
    (7 * U K Wb) (by have := U_nonneg (K := K) Wb; linarith) ?hI ?hB
  case hI =>
    rintro σ₀ k σ v w ⟨hp, ha, hc, hpw⟩
    refine ⟨hp, (ha.upd (by simp [E]) v).upd (by simp [E]) w, ?_, ?_⟩
    · rw [← hc]; simp [vupd_apply]
    · rw [← hpw]; simp [vupd_apply]
  case hB =>
    intro σ₀ k hk
    refine VT.conseq (VT.assume (A := Pre σ₀) (P := fun σ => Agr σ₀ σ E ∧
        σ 1 rCODE = σ₀ 1 rCODE + ∑ u ∈ Finset.range k,
          dig (σ₀ ct (cb + u)) δ * (σ₀ 1 rPW * 3 ^ u) ∧
        σ 1 rPW = σ₀ 1 rPW * 3 ^ k ∧
        σ 1 rTR = ((m - k : ℕ) : ℤ) ∧ σ 1 rT = σ₀ 1 rT + k ∧ σ 1 rONE = 1) (fun hpre => ?_))
      (fun σ ⟨⟨hp, ha, hc, hpw⟩, h1, h2, h3⟩ => ⟨hp, ha, hc, hpw, h1, h2, h3⟩)
      (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, w1, w2, w3, w4, w5, w6, w7⟩ := hpre
    obtain ⟨c1, c2, c3⟩ := w6 k hk.le
    obtain ⟨c1', c2', c3'⟩ := w6 (k + 1) hk
    obtain ⟨d1, d2, d3, d4⟩ := w7 k hk
    refine (VT_codeBody (K := K) (low := low) Wb ct cb k δ (σ₀ ct (cb + k))
      (σ₀ 1 rPW * 3 ^ k)).conseq ?_ ?_ (fun _ _ => le_rfl)
    · rintro σ ⟨ha, hc, hpw, h1, h2, h3⟩
      have hr : ∀ r, r ∉ E → σ 1 r = σ₀ 1 r := fun r hr => ha.reg hr
      rw [q3] at h2
      refine ⟨by rw [hr _ (by simp [E])]; exact q1, by rw [hr _ (by simp [E])]; exact q2,
        by rw [h2]; ring, by rw [hr _ (by simp [E])]; exact q6,
        by rw [hr _ (by simp [E])]; exact q7, hpw, by omega, by omega, by omega, ?_,
        w1, w2, le_trans (wordLen_mono (by simp; omega)) w3, ?_, w4, w5, d1, d2, d3, c2, d4,
        by rw [hc]; exact c3, ?_⟩
      · simp only [Int.toNat_natCast, toNat_cast_add]; rw [ha.frame (by omega)]
      · simpa using c1
      · rw [pow_succ, ← mul_assoc] at c2'; exact c2'
    · rintro σ σ' ⟨ha, hc, hpw, h1, h2, h3⟩ ⟨ha', hc', hpw'⟩
      refine ⟨⟨hpre, ha.trans (ha'.mono (by simp [E])), ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hc', hc, Finset.sum_range_succ]; ring
      · rw [hpw', pow_succ]; ring
      · rw [ha'.reg (by simp)]
      · rw [ha'.reg (by simp)]
      · rw [ha'.reg (by simp)]; exact h3
  refine hfor.conseq ?_ ?_ (fun _ _ => le_rfl)
  · intro σ hp
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, w1, w2, w3, w4, w5, w6, w7⟩ := hp
    refine ⟨⟨hp, Agr.refl _ _, by simp, by simp⟩, q4, q5, by rw [q3], ?_, w3⟩
    rw [q3]; simpa using w3
  · rintro σ σ' _ ⟨⟨_, ha, hc, hpw⟩, _⟩
    exact ⟨ha, hc, hpw⟩

end Code

theorem Agr.upd_both {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) (t i : ℕ) (v : ℤ) :
    Agr (vupd σ₀ t i v) (vupd σ t i v) E := by
  intro t' i' hti; rw [vupd_apply, vupd_apply]; split_ifs
  · rfl
  · exact h t' i' hti


/-! ## Map loop: `M[WT][WP+t] := (M[CT][CB+t] + DELTA) % 3` -/

def mapBody : Block :=
  (((((S1 (pAdd rA rCB rT)).seq (S1 (pRd rX rCT rA))).seq (S1 (pAdd rX rX rDELTA))).seq
    (S1 (pMod rX rX rTHREE))).seq (S1 (pAdd rA rWP rT))).seq (S1 (pWr rWT rA rX))

def mapLoop : Block := vFor rT rTR rONE mapBody

section Map
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_mapBody (st sb wt wp k : ℕ) (δ X : ℤ) :
    VT K low mapBody
      (fun σ => σ 1 rCT = st ∧ σ 1 rCB = sb ∧ σ 1 rWT = wt ∧ σ 1 rWP = wp ∧ σ 1 rT = k ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧ 2 ≤ st ∧ st < K ∧ 2 ≤ wt ∧ wt < K ∧
        σ st (sb + k) = X ∧
        wordLen (st : ℤ) ≤ Wb ∧ wordLen (sb : ℤ) ≤ Wb ∧ wordLen (wt : ℤ) ≤ Wb ∧
        wordLen (wp : ℤ) ≤ Wb ∧ wordLen (k : ℤ) ≤ Wb ∧ wordLen ((sb + k : ℕ) : ℤ) ≤ Wb ∧
        wordLen ((wp + k : ℕ) : ℤ) ≤ Wb ∧ wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧
        wordLen X ≤ Wb ∧ wordLen (X + δ) ≤ Wb)
      (fun σ σ' => Agr (vupd σ wt (wp + k) ((X + δ) % 3)) σ' [rA, rX])
      (fun _ => 6 * U K Wb) := by
  have h1 := (VT_add (K := K) (low := low) Wb rA rCB rT (by norm_num) (by norm_num)
    (by norm_num)).conseq (P' := fun σ => σ 1 rCT = st ∧ σ 1 rCB = sb ∧ σ 1 rWT = wt ∧
        σ 1 rWP = wp ∧ σ 1 rT = k ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧ 2 ≤ st ∧ st < K ∧ 2 ≤ wt ∧ wt < K ∧
        σ st (sb + k) = X ∧
        wordLen (st : ℤ) ≤ Wb ∧ wordLen (sb : ℤ) ≤ Wb ∧ wordLen (wt : ℤ) ≤ Wb ∧
        wordLen (wp : ℤ) ≤ Wb ∧ wordLen (k : ℤ) ≤ Wb ∧ wordLen ((sb + k : ℕ) : ℤ) ≤ Wb ∧
        wordLen ((wp + k : ℕ) : ℤ) ≤ Wb ∧ wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧
        wordLen X ≤ Wb ∧ wordLen (X + δ) ≤ Wb)
    (fun σ h => by
      obtain ⟨_, e1, _, _, e2, _, _, _, _, _, _, _, _, w1, _, _, w2, _⟩ := h; rw [e1, e2]
      exact ⟨w1, w2⟩)
    (fun _ _ _ h => h) (fun _ _ => le_rfl)
  have h := VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF h1
    (VT_rd (K := K) (low := low) Wb rX rCT rA (by norm_num) (by norm_num) (by norm_num)) ?m1)
    (VT_add (K := K) (low := low) Wb rX rX rDELTA (by norm_num) (by norm_num) (by norm_num)) ?m2)
    (VT_mod (K := K) (low := low) Wb rX rX rTHREE (by norm_num) (by norm_num) (by norm_num)) ?m3)
    (VT_add (K := K) (low := low) Wb rA rWP rT (by norm_num) (by norm_num) (by norm_num)) ?m4)
    (VT_wr (K := K) (low := low) Wb rWT rA rX (by norm_num) (by norm_num) (by norm_num)) ?m5
  · refine h.conseq (C' := fun _ => 6 * U K Wb) (fun _ h => h) ?_ (fun _ _ => by linarith)
    rintro σ σ' ⟨e0, e1, e2, e3, e4, e5, e6, h0, h1, h2, h3, eX, w1, w2, w3, w4, w5, w6, w7, w8,
      w9, w10, w11⟩ rfl
    have hs1 : st ≠ 1 := by omega
    norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, e6, eX, hs1]
    apply Agr.upd_both
    repeat (first | apply Agr.upd | exact Agr.refl _ _ | simp)
  all_goals (
    rintro σ ⟨e0, e1, e2, e3, e4, e5, e6, h0, h1, h2, h3, eX, w1, w2, w3, w4, w5, w6, w7, w8,
      w9, w10, w11⟩
    have hs1 : st ≠ 1 := by omega
    norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, e6, eX, hs1]
    (try and_intros) <;> first | assumption | omega |
      exact le_trans (wordLen_mod_le _ _) (max_le w11 w9))

/-- The memory after the first `m` steps of the map loop. -/
def mapF (σ : St) (wt wp st sb : ℕ) (δ : ℤ) (m : ℕ) : St := fun t i =>
  if t = wt ∧ wp ≤ i ∧ i < wp + m then (σ st (sb + (i - wp)) + δ) % 3 else σ t i

theorem mapF_zero (σ : St) (wt wp st sb : ℕ) (δ : ℤ) : mapF σ wt wp st sb δ 0 = σ := by
  funext t i; simp [mapF]

theorem mapF_succ (σ : St) (wt wp st sb : ℕ) (δ : ℤ) (m : ℕ) :
    mapF σ wt wp st sb δ (m + 1) =
      vupd (mapF σ wt wp st sb δ m) wt (wp + m) ((σ st (sb + m) + δ) % 3) := by
  funext t i; simp only [mapF, vupd_apply]
  by_cases h1 : t = wt ∧ i = wp + m
  · obtain ⟨rfl, rfl⟩ := h1; simp
  · rw [if_neg h1]
    by_cases h2 : t = wt ∧ wp ≤ i ∧ i < wp + m
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, by omega⟩]
    · rw [if_neg h2, if_neg]; omega

theorem mapF_ne (σ : St) (wt wp st sb : ℕ) (δ : ℤ) (m t : ℕ) (h : t ≠ wt) (i : ℕ) :
    mapF σ wt wp st sb δ m t i = σ t i := by simp [mapF, h]

theorem VT_mapLoop (st sb wt wp m : ℕ) (δ : ℤ) :
    VT K low mapLoop
      (fun σ => σ 1 rCT = st ∧ σ 1 rCB = sb ∧ σ 1 rWT = wt ∧ σ 1 rWP = wp ∧ σ 1 rT = 0 ∧
        σ 1 rTR = m ∧ σ 1 rONE = 1 ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧ 2 ≤ st ∧ st < K ∧ 2 ≤ wt ∧ wt < K ∧ st ≠ wt ∧
        wordLen (st : ℤ) ≤ Wb ∧ wordLen (sb : ℤ) ≤ Wb ∧ wordLen (wt : ℤ) ≤ Wb ∧
        wordLen (wp : ℤ) ≤ Wb ∧ wordLen (m : ℤ) ≤ Wb ∧ wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧
        (∀ t ≤ m, wordLen ((sb + t : ℕ) : ℤ) ≤ Wb ∧ wordLen ((wp + t : ℕ) : ℤ) ≤ Wb) ∧
        (∀ t < m, wordLen (σ st (sb + t)) ≤ Wb ∧ wordLen (σ st (sb + t) + δ) ≤ Wb))
      (fun σ σ' => Agr (mapF σ wt wp st sb δ m) σ' [rA, rX, rT, rTR])
      (fun _ => m * (6 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  let E := [rA, rX, rT, rTR]
  let Pre : St → Prop := fun σ => σ 1 rCT = st ∧ σ 1 rCB = sb ∧ σ 1 rWT = wt ∧ σ 1 rWP = wp ∧
        σ 1 rT = 0 ∧ σ 1 rTR = m ∧ σ 1 rONE = 1 ∧
        σ 1 rDELTA = δ ∧ σ 1 rTHREE = 3 ∧ 2 ≤ st ∧ st < K ∧ 2 ≤ wt ∧ wt < K ∧ st ≠ wt ∧
        wordLen (st : ℤ) ≤ Wb ∧ wordLen (sb : ℤ) ≤ Wb ∧ wordLen (wt : ℤ) ≤ Wb ∧
        wordLen (wp : ℤ) ≤ Wb ∧ wordLen (m : ℤ) ≤ Wb ∧ wordLen δ ≤ Wb ∧ wordLen (3 : ℤ) ≤ Wb ∧
        (∀ t ≤ m, wordLen ((sb + t : ℕ) : ℤ) ≤ Wb ∧ wordLen ((wp + t : ℕ) : ℤ) ≤ Wb) ∧
        (∀ t < m, wordLen (σ st (sb + t)) ≤ Wb ∧ wordLen (σ st (sb + t) + δ) ≤ Wb)
  let I : St → ℕ → St → Prop := fun σ₀ k σ => Pre σ₀ ∧ Agr (mapF σ₀ wt wp st sb δ k) σ E
  have hfor := VT_for (K := K) (low := low) (rt := rT) (rr := rTR) (r1 := rONE) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B := mapBody) m Wb I
    (6 * U K Wb) (by have := U_nonneg (K := K) Wb; linarith) ?hI ?hB
  case hI =>
    rintro σ₀ k σ v w ⟨hp, ha⟩
    exact ⟨hp, (ha.upd (by simp [E]) v).upd (by simp [E]) w⟩
  case hB =>
    intro σ₀ k hk
    refine VT.conseq (VT.assume (A := Pre σ₀) (P := fun σ => Agr (mapF σ₀ wt wp st sb δ k) σ E ∧
        σ 1 rTR = ((m - k : ℕ) : ℤ) ∧ σ 1 rT = σ₀ 1 rT + k ∧ σ 1 rONE = 1) (fun hpre => ?_))
      (fun σ ⟨⟨hp, ha⟩, h1, h2, h3⟩ => ⟨hp, ha, h1, h2, h3⟩)
      (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, w1, w2, w3, w4, w5, w6, w7,
      w8, w9⟩ := hpre
    obtain ⟨c1, c2⟩ := w8 k hk.le
    obtain ⟨d1, d2⟩ := w9 k hk
    refine (VT_mapBody (K := K) (low := low) Wb st sb wt wp k δ (σ₀ st (sb + k))).conseq ?_ ?_
      (fun _ _ => le_rfl)
    · rintro σ ⟨ha, h1, h2, h3⟩
      have hr : ∀ r, r ∉ E → σ 1 r = σ₀ 1 r := fun r hr => by
        rw [ha.reg hr, mapF_ne _ _ _ _ _ _ _ _ (by omega)]
      rw [q5] at h2
      refine ⟨by rw [hr _ (by simp [E])]; exact q1, by rw [hr _ (by simp [E])]; exact q2,
        by rw [hr _ (by simp [E])]; exact q3, by rw [hr _ (by simp [E])]; exact q4,
        by rw [h2]; ring, by rw [hr _ (by simp [E])]; exact q8,
        by rw [hr _ (by simp [E])]; exact q9, q10, q11, q12, q13, ?_, w1, w2, w3, w4,
        le_trans (wordLen_mono (by simp; omega)) w5, c1, c2, w6, w7, d1, d2⟩
      rw [ha.frame (by omega), mapF_ne _ _ _ _ _ _ _ _ q14]
    · rintro σ σ' ⟨ha, h1, h2, h3⟩ ha'
      refine ⟨⟨hpre, ?_⟩, ?_, ?_, ?_⟩
      · rw [mapF_succ]
        exact (ha.upd_both _ _ _).trans (ha'.mono (by simp [E]))
      · rw [ha'.reg (by simp), vupd_apply, if_neg (by omega)]
      · rw [ha'.reg (by simp), vupd_apply, if_neg (by omega)]
      · rw [ha'.reg (by simp), vupd_apply, if_neg (by omega)]; exact h3
  refine hfor.conseq ?_ ?_ (fun _ _ => le_rfl)
  · intro σ hp
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, w1, w2, w3, w4, w5, w6, w7,
      w8, w9⟩ := hp
    refine ⟨⟨hp, by rw [mapF_zero]; exact Agr.refl _ _⟩, q6, q7, by rw [q5], ?_, w5⟩
    rw [q5]; simpa using w5
  · rintro σ σ' _ ⟨⟨_, ha⟩, _⟩
    exact ha

end Map

/-! ## Sum loop: `s := I[B1+t] + I[B2+t]; M[WT][WP+t] := s; ACC += s (s - 1)` -/

def sumBody : Block :=
  (((((((((S1 (pAdd rA rBASE rT)).seq (S1 (pRd rX rTI rA))).seq (S1 (pAdd rA rBASE2 rT))).seq
    (S1 (pRd rY rTI rA))).seq (S1 (pAdd rX rX rY))).seq (S1 (pAdd rA rWP rT))).seq
    (S1 (pWr rWT rA rX))).seq (S1 (pSub rY rX rONE))).seq (S1 (pMul rY rX rY))).seq
    (S1 (pAdd rACC rACC rY))

def sumLoop : Block := vFor rT rTR rONE sumBody

def sumF (σ : St) (wt wp b1 b2 m : ℕ) : St := fun t i =>
  if t = wt ∧ wp ≤ i ∧ i < wp + m then σ 2 (b1 + (i - wp)) + σ 2 (b2 + (i - wp)) else σ t i

theorem sumF_zero (σ : St) (wt wp b1 b2 : ℕ) : sumF σ wt wp b1 b2 0 = σ := by
  funext t i; simp [sumF]

theorem sumF_succ (σ : St) (wt wp b1 b2 m : ℕ) :
    sumF σ wt wp b1 b2 (m + 1) =
      vupd (sumF σ wt wp b1 b2 m) wt (wp + m) (σ 2 (b1 + m) + σ 2 (b2 + m)) := by
  funext t i; simp only [sumF, vupd_apply]
  by_cases h1 : t = wt ∧ i = wp + m
  · obtain ⟨rfl, rfl⟩ := h1; simp
  · rw [if_neg h1]
    by_cases h2 : t = wt ∧ wp ≤ i ∧ i < wp + m
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, by omega⟩]
    · rw [if_neg h2, if_neg]; omega

theorem sumF_ne (σ : St) (wt wp b1 b2 m t : ℕ) (h : t ≠ wt) (i : ℕ) :
    sumF σ wt wp b1 b2 m t i = σ t i := by simp [sumF, h]

section Sum
variable {K : ℕ} {low : ℕ → ℤ} (Wb : ℕ)

theorem VT_sumBody (b1 b2 wt wp k : ℕ) (X Y : ℤ) :
    VT K low sumBody
      (fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE = b1 ∧ σ 1 rBASE2 = b2 ∧ σ 1 rWT = wt ∧ σ 1 rWP = wp ∧
        σ 1 rT = k ∧ σ 1 rONE = 1 ∧ 2 < K ∧ wt < K ∧ wt ≠ 1 ∧ wt ≠ 2 ∧
        σ 2 (b1 + k) = X ∧ σ 2 (b2 + k) = Y ∧
        wordLen (2 : ℤ) ≤ Wb ∧ wordLen (b1 : ℤ) ≤ Wb ∧ wordLen (b2 : ℤ) ≤ Wb ∧
        wordLen (wt : ℤ) ≤ Wb ∧
        wordLen (wp : ℤ) ≤ Wb ∧ wordLen (k : ℤ) ≤ Wb ∧ wordLen ((b1 + k : ℕ) : ℤ) ≤ Wb ∧
        wordLen ((b2 + k : ℕ) : ℤ) ≤ Wb ∧ wordLen ((wp + k : ℕ) : ℤ) ≤ Wb ∧
        wordLen X ≤ Wb ∧ wordLen Y ≤ Wb ∧ wordLen (X + Y) ≤ Wb ∧ wordLen (X + Y - 1) ≤ Wb ∧
        wordLen (1 : ℤ) ≤ Wb ∧ wordLen ((X + Y) * (X + Y - 1)) ≤ Wb ∧ wordLen (σ 1 rACC) ≤ Wb)
      (fun σ σ' => Agr (vupd σ wt (wp + k) (X + Y)) σ' [rA, rX, rY, rACC] ∧
        σ' 1 rACC = σ 1 rACC + (X + Y) * (X + Y - 1))
      (fun _ => 10 * U K Wb) := by
  have h1 := (VT_add (K := K) (low := low) Wb rA rBASE rT (by norm_num) (by norm_num)
    (by norm_num)).conseq (P' := fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE = b1 ∧ σ 1 rBASE2 = b2 ∧
        σ 1 rWT = wt ∧ σ 1 rWP = wp ∧
        σ 1 rT = k ∧ σ 1 rONE = 1 ∧ 2 < K ∧ wt < K ∧ wt ≠ 1 ∧ wt ≠ 2 ∧
        σ 2 (b1 + k) = X ∧ σ 2 (b2 + k) = Y ∧
        wordLen (2 : ℤ) ≤ Wb ∧ wordLen (b1 : ℤ) ≤ Wb ∧ wordLen (b2 : ℤ) ≤ Wb ∧
        wordLen (wt : ℤ) ≤ Wb ∧
        wordLen (wp : ℤ) ≤ Wb ∧ wordLen (k : ℤ) ≤ Wb ∧ wordLen ((b1 + k : ℕ) : ℤ) ≤ Wb ∧
        wordLen ((b2 + k : ℕ) : ℤ) ≤ Wb ∧ wordLen ((wp + k : ℕ) : ℤ) ≤ Wb ∧
        wordLen X ≤ Wb ∧ wordLen Y ≤ Wb ∧ wordLen (X + Y) ≤ Wb ∧ wordLen (X + Y - 1) ≤ Wb ∧
        wordLen (1 : ℤ) ≤ Wb ∧ wordLen ((X + Y) * (X + Y - 1)) ≤ Wb ∧ wordLen (σ 1 rACC) ≤ Wb)
    (fun σ h => by
      obtain ⟨_, e1, _, _, _, e2, _, _, _, _, _, _, _, _, w1, _, _, _, w2, _⟩ := h; rw [e1, e2]
      exact ⟨w1, w2⟩)
    (fun _ _ _ h => h) (fun _ _ => le_rfl)
  have h := VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF (VT_seqF h1
    (VT_rd (K := K) (low := low) Wb rX rTI rA (by norm_num) (by norm_num) (by norm_num)) ?m1)
    (VT_add (K := K) (low := low) Wb rA rBASE2 rT (by norm_num) (by norm_num) (by norm_num)) ?m2)
    (VT_rd (K := K) (low := low) Wb rY rTI rA (by norm_num) (by norm_num) (by norm_num)) ?m3)
    (VT_add (K := K) (low := low) Wb rX rX rY (by norm_num) (by norm_num) (by norm_num)) ?m4)
    (VT_add (K := K) (low := low) Wb rA rWP rT (by norm_num) (by norm_num) (by norm_num)) ?m5)
    (VT_wr (K := K) (low := low) Wb rWT rA rX (by norm_num) (by norm_num) (by norm_num)) ?m6)
    (VT_sub (K := K) (low := low) Wb rY rX rONE (by norm_num) (by norm_num) (by norm_num)) ?m7)
    (VT_mul (K := K) (low := low) Wb rY rX rY (by norm_num) (by norm_num) (by norm_num)) ?m8)
    (VT_add (K := K) (low := low) Wb rACC rACC rY (by norm_num) (by norm_num) (by norm_num)) ?m9
  · refine h.conseq (C' := fun _ => 10 * U K Wb) (fun _ h => h) ?_ (fun _ _ => by linarith)
    rintro σ σ' ⟨e0, e1, e2, e3, e4, e5, e6, h0, h1, h2, h3, eX, eY, w0, w1, w2, w3, w4, w5, w6,
      w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ rfl
    have hw1 : wt ≠ 1 := h2
    refine ⟨?_, ?_⟩
    · norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, e6, eX, eY, hw1, Ne.symm hw1, h3]
      repeat (first | apply Agr.upd | apply Agr.upd_both | exact Agr.refl _ _ | simp)
    · norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, e6, eX, eY, hw1, Ne.symm hw1, h3]
  all_goals (
    rintro σ ⟨e0, e1, e2, e3, e4, e5, e6, h0, h1, h2, h3, eX, eY, w0, w1, w2, w3, w4, w5, w6,
      w7, w8, w9, w10, w11, w12, w13, w14, w15⟩
    have hw1 : wt ≠ 1 := h2
    norm_num [vupd_apply, e0, e1, e2, e3, e4, e5, e6, eX, eY, hw1, Ne.symm hw1, h3]
    (try and_intros) <;> first | assumption | omega)

/-- `s (s - 1)` for the pair sum at position `u`. -/
def sq1 (σ : St) (b1 b2 u : ℕ) : ℤ :=
  (σ 2 (b1 + u) + σ 2 (b2 + u)) * (σ 2 (b1 + u) + σ 2 (b2 + u) - 1)

theorem VT_sumLoop (b1 b2 wt wp m : ℕ) :
    VT K low sumLoop
      (fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE = b1 ∧ σ 1 rBASE2 = b2 ∧ σ 1 rWT = wt ∧ σ 1 rWP = wp ∧
        σ 1 rT = 0 ∧ σ 1 rTR = m ∧ σ 1 rONE = 1 ∧ 2 < K ∧ wt < K ∧ wt ≠ 1 ∧ wt ≠ 2 ∧
        wordLen (2 : ℤ) ≤ Wb ∧ wordLen (b1 : ℤ) ≤ Wb ∧ wordLen (b2 : ℤ) ≤ Wb ∧
        wordLen (wt : ℤ) ≤ Wb ∧ wordLen (wp : ℤ) ≤ Wb ∧ wordLen (m : ℤ) ≤ Wb ∧
        wordLen (1 : ℤ) ≤ Wb ∧
        (∀ t ≤ m, wordLen ((b1 + t : ℕ) : ℤ) ≤ Wb ∧ wordLen ((b2 + t : ℕ) : ℤ) ≤ Wb ∧
          wordLen ((wp + t : ℕ) : ℤ) ≤ Wb ∧
          wordLen (σ 1 rACC + ∑ u ∈ Finset.range t, sq1 σ b1 b2 u) ≤ Wb) ∧
        (∀ t < m, wordLen (σ 2 (b1 + t)) ≤ Wb ∧ wordLen (σ 2 (b2 + t)) ≤ Wb ∧
          wordLen (σ 2 (b1 + t) + σ 2 (b2 + t)) ≤ Wb ∧
          wordLen (σ 2 (b1 + t) + σ 2 (b2 + t) - 1) ≤ Wb ∧ wordLen (sq1 σ b1 b2 t) ≤ Wb))
      (fun σ σ' => Agr (sumF σ wt wp b1 b2 m) σ' [rA, rX, rY, rACC, rT, rTR] ∧
        σ' 1 rACC = σ 1 rACC + ∑ u ∈ Finset.range m, sq1 σ b1 b2 u)
      (fun _ => m * (10 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  let E := [rA, rX, rY, rACC, rT, rTR]
  let Pre : St → Prop := fun σ => σ 1 rTI = 2 ∧ σ 1 rBASE = b1 ∧ σ 1 rBASE2 = b2 ∧
        σ 1 rWT = wt ∧ σ 1 rWP = wp ∧
        σ 1 rT = 0 ∧ σ 1 rTR = m ∧ σ 1 rONE = 1 ∧ 2 < K ∧ wt < K ∧ wt ≠ 1 ∧ wt ≠ 2 ∧
        wordLen (2 : ℤ) ≤ Wb ∧ wordLen (b1 : ℤ) ≤ Wb ∧ wordLen (b2 : ℤ) ≤ Wb ∧
        wordLen (wt : ℤ) ≤ Wb ∧ wordLen (wp : ℤ) ≤ Wb ∧ wordLen (m : ℤ) ≤ Wb ∧
        wordLen (1 : ℤ) ≤ Wb ∧
        (∀ t ≤ m, wordLen ((b1 + t : ℕ) : ℤ) ≤ Wb ∧ wordLen ((b2 + t : ℕ) : ℤ) ≤ Wb ∧
          wordLen ((wp + t : ℕ) : ℤ) ≤ Wb ∧
          wordLen (σ 1 rACC + ∑ u ∈ Finset.range t, sq1 σ b1 b2 u) ≤ Wb) ∧
        (∀ t < m, wordLen (σ 2 (b1 + t)) ≤ Wb ∧ wordLen (σ 2 (b2 + t)) ≤ Wb ∧
          wordLen (σ 2 (b1 + t) + σ 2 (b2 + t)) ≤ Wb ∧
          wordLen (σ 2 (b1 + t) + σ 2 (b2 + t) - 1) ≤ Wb ∧ wordLen (sq1 σ b1 b2 t) ≤ Wb)
  let I : St → ℕ → St → Prop := fun σ₀ k σ => Pre σ₀ ∧ Agr (sumF σ₀ wt wp b1 b2 k) σ E ∧
    σ 1 rACC = σ₀ 1 rACC + ∑ u ∈ Finset.range k, sq1 σ₀ b1 b2 u
  have hfor := VT_for (K := K) (low := low) (rt := rT) (rr := rTR) (r1 := rONE) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B := sumBody) m Wb I
    (10 * U K Wb) (by have := U_nonneg (K := K) Wb; linarith) ?hI ?hB
  case hI =>
    rintro σ₀ k σ v w ⟨hp, ha, hc⟩
    refine ⟨hp, (ha.upd (by simp [E]) v).upd (by simp [E]) w, ?_⟩
    rw [← hc]; simp [vupd_apply]
  case hB =>
    intro σ₀ k hk
    refine VT.conseq (VT.assume (A := Pre σ₀) (P := fun σ => Agr (sumF σ₀ wt wp b1 b2 k) σ E ∧
        σ 1 rACC = σ₀ 1 rACC + ∑ u ∈ Finset.range k, sq1 σ₀ b1 b2 u ∧
        σ 1 rTR = ((m - k : ℕ) : ℤ) ∧ σ 1 rT = σ₀ 1 rT + k ∧ σ 1 rONE = 1) (fun hpre => ?_))
      (fun σ ⟨⟨hp, ha, hc⟩, h1, h2, h3⟩ => ⟨hp, ha, hc, h1, h2, h3⟩)
      (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, w0, w1, w2, w3, w4, w5, w6, w7,
      w8⟩ := hpre
    obtain ⟨c1, c2, c3, c4⟩ := w7 k hk.le
    obtain ⟨d1, d2, d3, d4, d5⟩ := w8 k hk
    refine (VT_sumBody (K := K) (low := low) Wb b1 b2 wt wp k (σ₀ 2 (b1 + k))
      (σ₀ 2 (b2 + k))).conseq ?_ ?_ (fun _ _ => le_rfl)
    · rintro σ ⟨ha, hc, h1, h2, h3⟩
      have hr : ∀ r, r ∉ E → σ 1 r = σ₀ 1 r := fun r hr => by
        rw [ha.reg hr, sumF_ne _ _ _ _ _ _ _ (by omega)]
      have hf : ∀ i, σ 2 i = σ₀ 2 i := fun i => by
        rw [ha.frame (by omega), sumF_ne _ _ _ _ _ _ _ (Ne.symm q12)]
      rw [q6] at h2
      refine ⟨by rw [hr _ (by simp [E])]; exact q1, by rw [hr _ (by simp [E])]; exact q2,
        by rw [hr _ (by simp [E])]; exact q3, by rw [hr _ (by simp [E])]; exact q4,
        by rw [hr _ (by simp [E])]; exact q5, by rw [h2]; ring, h3, q9, q10, q11, q12,
        hf _, hf _, w0, w1, w2, w3, w4, le_trans (wordLen_mono (by simp; omega)) w5,
        c1, c2, c3, d1, d2, d3, d4, w6, d5, by rw [hc]; exact c4⟩
    · rintro σ σ' ⟨ha, hc, h1, h2, h3⟩ ⟨ha', hc'⟩
      refine ⟨⟨hpre, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [sumF_succ]
        exact (ha.upd_both _ _ _).trans (ha'.mono (by simp [E]))
      · rw [hc', hc, Finset.sum_range_succ]; simp only [sq1]; ring
      · rw [ha'.reg (by simp), vupd_apply, if_neg (by omega)]
      · rw [ha'.reg (by simp), vupd_apply, if_neg (by omega)]
      · rw [ha'.reg (by simp), vupd_apply, if_neg (by omega)]; exact h3
  refine hfor.conseq ?_ ?_ (fun _ _ => le_rfl)
  · intro σ hp
    have ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, w0, w1, w2, w3, w4, w5, w6, w7,
      w8⟩ := hp
    refine ⟨⟨hp, by rw [sumF_zero]; exact Agr.refl _ _, by simp⟩, q7, q8, by rw [q6], ?_, w5⟩
    rw [q6]; simpa using w5
  · rintro σ σ' _ ⟨⟨_, ha, hc⟩, _⟩
    exact ⟨ha, hc⟩

end Sum

end L28
end SubsetSumPartialMatch.SubsetSum


