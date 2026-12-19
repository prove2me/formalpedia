-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:34:13.335374+00:00
-- url     : https://prove2.me/submissions/c190218a-d0ff-4f94-91f0-5b7f8b768d61

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget
import Theorems.hex_f2.hex_b3.Thm_AutobidInapprox_equilibrium_responsive
import Theorems.hex_26.hex_88.Thm_AutobidInapprox_clause_msafe_general
import Theorems.hex_fb.hex_d2.Thm_AutobidInapprox_clause_gadget_msafe_others

noncomputable section
open Classical
open AutobidInapprox

namespace CGE

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL0 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 0 = 1 / M := by simp [clauseGadget, h0, h1]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]

def mm : Fin (k + 2) → ℝ := fun i => if i = 0 then M / (1 + ε) else if i = 1 then 1 else M

def y : ℝ := ε * M / (M - 1 - ε)

def xx : Fin (k + 2) → Fin 2 → ℝ := fun i j =>
  if i = 0 then (if j = 0 then 1 else y ε M) else if i = 1 then (if j = 0 then 0 else 1 - y ε M)
  else 0

lemma m0 : mm k ε M 0 = M / (1 + ε) := by simp [mm]
lemma m1 : mm k ε M 1 = 1 := by simp [mm, one_ne k]
lemma mL (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) : mm k ε M i = M := by simp [mm, h0, h1]

lemma x00 : xx k ε M 0 0 = 1 := by simp [xx]
lemma x01 : xx k ε M 0 1 = y ε M := by simp [xx]
lemma x10 : xx k ε M 1 0 = 0 := by simp [xx, one_ne k]
lemma x11 : xx k ε M 1 1 = 1 - y ε M := by simp [xx, one_ne k]
lemma xL (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) (j : Fin 2) : xx k ε M i j = 0 := by
  simp [xx, h0, h1]

lemma ho_eq {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N) (j : S)
    (b : ℝ) (hb : 0 ≤ b) (h1 : ∀ i', i' ≠ i → I.bid m i' j ≤ b) (i0 : N) (hi0 : i0 ≠ i)
    (h2 : I.bid m i0 j = b) : I.highestOther m i j = b := by
  unfold Instance.highestOther
  refine le_antisymm ((Finset.fold_max_le b).2 ⟨hb, fun k hk => h1 k ?_⟩)
    ((Finset.le_fold_max b).2 (Or.inr ⟨i0, by simp [hi0], le_of_eq h2.symm⟩))
  simp at hk; exact hk

lemma sum01 (f : Fin (k + 2) → ℝ) (hf : ∀ i, i ≠ 0 → i ≠ 1 → f i = 0) :
    ∑ i, f i = f 0 + f 1 := by
  rw [Finset.sum_eq_add (0 : Fin (k + 2)) 1 (one_ne k).symm
    (fun c _ hc => hf c hc.1 hc.2) (by simp) (by simp)]

end CGE

theorem solution (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hM : (1 + ε) / (1 - ε) ≤ M) :
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧ x 0 0 = 1 ∧ x 0 1 = ε * M / (M - 1 - ε) ∧
      x 1 1 = 1 - ε * M / (M - 1 - ε) ∧
      ∀ (T : ℕ), 1 ≤ T → ∀ α β μ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ μ →
        (clauseGadget k ε M).IsResponsive T α β μ (fun _ => m) (fun _ => x) := by
  set I := clauseGadget k ε M with hI
  have h1e : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := by linarith
  have hM' : (1 + ε) * 1 / (1 - ε) * (1 - ε) = 1 + ε := by field_simp
  have hMge : 1 + ε ≤ M * (1 - ε) := by rw [div_le_iff₀ h1me] at hM; linarith
  have hMgt : 1 + ε < M := by nlinarith
  have hM0 : 0 < M := by linarith
  have hD : 0 < M - 1 - ε := by linarith
  -- the fraction `y`
  have hy0 : 0 ≤ CGE.y ε M := by unfold CGE.y; positivity
  have hy1 : CGE.y ε M ≤ 1 := by
    unfold CGE.y; rw [div_le_one hD]; nlinarith
  have hyeq : (1 + ε) + CGE.y ε M * ((1 + ε) / M) = 1 + CGE.y ε M := by
    unfold CGE.y; field_simp; ring
  -- a label autobidder exists
  have hk2 : (2 : ℕ) < k + 2 := by omega
  set l : Fin (k + 2) := ⟨2, hk2⟩ with hl
  have hl0 : l ≠ 0 := by simp [hl, Fin.ext_iff]
  have hl1 : l ≠ 1 := by simp [hl, Fin.ext_iff]
  -- bids
  have bid : ∀ i j, I.bid (CGE.mm k ε M) i j = CGE.mm k ε M i * I.val i j := fun _ _ => rfl
  have bC0 : I.bid (CGE.mm k ε M) 0 0 = M := by
    rw [bid, CGE.m0, CGE.vC0]; field_simp
  have bC1 : I.bid (CGE.mm k ε M) 0 1 = 1 := by
    rw [bid, CGE.m0, CGE.vC1]; field_simp
  have bI0 : I.bid (CGE.mm k ε M) 1 0 = 0 := by rw [bid, CGE.vI0]; ring
  have bI1 : I.bid (CGE.mm k ε M) 1 1 = 1 := by rw [bid, CGE.m1, CGE.vI1]; ring
  have bL0 : ∀ i, i ≠ 0 → i ≠ 1 → I.bid (CGE.mm k ε M) i 0 = 1 := by
    intro i h0 h1; rw [bid, CGE.mL k ε M i h0 h1, CGE.vL0 k ε M i h0 h1]; field_simp
  have bL1 : ∀ i, i ≠ 0 → i ≠ 1 → I.bid (CGE.mm k ε M) i 1 = 0 := by
    intro i h0 h1; rw [bid, CGE.vL1 k ε M i h0 h1]; ring
  -- bounds on bids per item
  have bnd0 : ∀ i, I.bid (CGE.mm k ε M) i 0 ≤ M := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [bC0]
    by_cases h1 : i = 1
    · subst h1; rw [bI0]; linarith
    rw [bL0 i h0 h1]; linarith
  have bnd1 : ∀ i, I.bid (CGE.mm k ε M) i 1 ≤ 1 := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [bC1]
    by_cases h1 : i = 1
    · subst h1; rw [bI1]
    rw [bL1 i h0 h1]; linarith
  have bnd0' : ∀ i, i ≠ 0 → I.bid (CGE.mm k ε M) i 0 ≤ 1 := by
    intro i h0
    by_cases h1 : i = 1
    · subst h1; rw [bI0]; linarith
    rw [bL0 i h0 h1]
  -- prices
  have hres : ∀ i j, I.effReserve i j = 0 := by
    intro i j; simp [Instance.effReserve, hI, clauseGadget]
  have price : ∀ i j, I.price (CGE.mm k ε M) i j = max 0 (I.highestOther (CGE.mm k ε M) i j) := by
    intro i j; simp only [Instance.price, hres]
  have hoC0 : I.highestOther (CGE.mm k ε M) 0 0 = 1 :=
    CGE.ho_eq I _ 0 0 1 zero_le_one (fun i' hi' => bnd0' i' hi') l hl0 (bL0 l hl0 hl1)
  have hoC1 : I.highestOther (CGE.mm k ε M) 0 1 = 1 :=
    CGE.ho_eq I _ 0 1 1 zero_le_one (fun i' _ => bnd1 i') 1 (CGE.one_ne k) bI1
  have hoI1 : I.highestOther (CGE.mm k ε M) 1 1 = 1 :=
    CGE.ho_eq I _ 1 1 1 zero_le_one (fun i' _ => bnd1 i') 0 (CGE.one_ne k).symm bC1
  have pC0 : I.price (CGE.mm k ε M) 0 0 = 1 := by rw [price, hoC0]; norm_num
  have pC1 : I.price (CGE.mm k ε M) 0 1 = 1 := by rw [price, hoC1]; norm_num
  have pI1 : I.price (CGE.mm k ε M) 1 1 = 1 := by rw [price, hoI1]; norm_num
  have hIM : I.M = M := rfl
  have heq : I.IsEquilibrium (CGE.mm k ε M) (CGE.xx k ε M) := by
    refine ⟨fun i => ?_, fun i j => ?_, fun i j hx => ?_, fun j => ?_, fun i => ?_, fun i hi => ?_⟩
    · rw [hIM]
      by_cases h0 : i = 0
      · subst h0; rw [CGE.m0]
        exact ⟨by rw [le_div_iff₀ h1e]; linarith, div_le_self hM0.le (by linarith)⟩
      by_cases h1 : i = 1
      · subst h1; rw [CGE.m1]; exact ⟨le_rfl, by linarith⟩
      rw [CGE.mL k ε M i h0 h1]; exact ⟨by linarith, le_rfl⟩
    · by_cases h0 : i = 0
      · subst h0; fin_cases j <;> simp [CGE.xx, hy0, hy1]
      by_cases h1 : i = 1
      · subst h1; fin_cases j <;> simp [CGE.xx, CGE.one_ne k, hy0, hy1]
      rw [CGE.xL k ε M i h0 h1]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hres]
      by_cases h0 : i = 0
      · subst h0
        have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj01 with rfl | rfl
        · exact ⟨fun i' => by rw [bC0]; exact bnd0 i', by rw [bC0]; exact hM0.le⟩
        · exact ⟨fun i' => by rw [bC1]; exact bnd1 i', by rw [bC1]; exact zero_le_one⟩
      by_cases h1 : i = 1
      · subst h1
        have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj01 with rfl | rfl
        · rw [CGE.x10] at hx; exact absurd hx (lt_irrefl 0)
        · exact ⟨fun i' => by rw [bI1]; exact bnd1 i', by rw [bI1]; exact zero_le_one⟩
      rw [CGE.xL k ε M i h0 h1] at hx; exact absurd hx (lt_irrefl 0)
    · have hs : ∑ i, CGE.xx k ε M i j = 1 := by
        rw [CGE.sum01 k (fun i => CGE.xx k ε M i j) (fun i h0 h1 => CGE.xL k ε M i h0 h1 j)]
        have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj01 with rfl | rfl
        · rw [CGE.x00, CGE.x10]; ring
        · rw [CGE.x01, CGE.x11]; ring
      exact ⟨le_of_eq hs, fun h => absurd hs (ne_of_lt h)⟩
    · simp only [Fin.sum_univ_two]
      by_cases h0 : i = 0
      · subst h0
        rw [CGE.x00, CGE.x01, pC0, pC1, CGE.vC0, CGE.vC1]; linarith
      by_cases h1 : i = 1
      · subst h1
        rw [CGE.x10, CGE.x11, pI1, CGE.vI0, CGE.vI1]; ring_nf; try simp
      rw [CGE.xL k ε M i h0 h1, CGE.xL k ε M i h0 h1]; simp
    · simp only [Fin.sum_univ_two]
      by_cases h0 : i = 0
      · subst h0
        rw [CGE.x00, CGE.x01, pC0, pC1, CGE.vC0, CGE.vC1]; linarith
      by_cases h1 : i = 1
      · subst h1
        rw [CGE.x10, CGE.x11, pI1, CGE.vI0, CGE.vI1]; ring_nf; try simp
      exfalso; apply hi; rw [CGE.mL k ε M i h0 h1, hIM]
  refine ⟨CGE.mm k ε M, CGE.xx k ε M, heq, CGE.x00 k ε M, CGE.x01 k ε M, CGE.x11 k ε M, ?_⟩
  intro T hT α β μ hα hβ hμ
  have hNR : I.NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hsafe : ∀ i, I.msafe μ i ≤ CGE.mm k ε M i := by
    intro i
    by_cases h0 : i = 0
    · subst h0
      rw [(clause_msafe_general k ε μ M hε hMgt).1, CGE.m0]
      have : 0 ≤ M / (1 + ε) := by positivity
      nlinarith
    by_cases h1 : i = 1
    · subst h1
      rw [(clause_gadget_msafe_others k ε μ M hε hMgt).1, CGE.m1]; norm_num
    rw [(clause_gadget_msafe_others k ε μ M hε hMgt).2 i h0 h1, CGE.mL k ε M i h0 h1]
    nlinarith
  exact (equilibrium_responsive I hNR _ _ heq T hT α β μ hα hβ hsafe).1
