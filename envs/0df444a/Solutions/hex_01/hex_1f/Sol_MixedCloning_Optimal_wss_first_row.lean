-- Prove2me | solution 1 for MixedCloning.Optimal.wss_first_row
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:49:11.210169+00:00
-- url     : https://prove2.me/submissions/8e905d69-8f93-4c1a-bf17-c242276e4e3b

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Theorems.hex_43.hex_36.Thm_MixedCloning_Optimal_hook_content_formula
import Theorems.hex_49.hex_81.Thm_QAlgorithms_Papers_Independent_Next46_P26_hookLengthFormula

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

namespace WSN

lemma mem_diagramsInBox {h w : ℕ} {L : YoungDiagram} :
    L ∈ diagramsInBox h w ↔ ∀ c ∈ L, c.1 < h ∧ c.2 < w := by
  unfold diagramsInBox
  simp only [Finset.mem_biUnion, Finset.mem_powerset]
  constructor
  · rintro ⟨S, hS, hL⟩
    split_ifs at hL with hs
    · rw [Finset.mem_singleton] at hL
      subst hL
      intro c hc
      have := hS hc
      simpa [Finset.mem_product] using this
    · simp at hL
  · intro hL
    refine ⟨L.cells, ?_, ?_⟩
    · intro c hc
      have := hL c hc
      simp [Finset.mem_product, this.1, this.2]
    · rw [dif_pos L.isLowerSet]
      simp

lemma rowLen_eq_of {μ : YoungDiagram} {i m : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < m) :
    μ.rowLen i = m := by
  apply le_antisymm
  · by_contra hc
    have := (h m).1 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    omega
  · by_contra hc
    have := YoungDiagram.mem_iff_lt_rowLen.1 ((h (μ.rowLen i)).2 (by omega))
    omega

lemma ext_rowLen {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, h]

lemma rowLen_pos_iff (μ : YoungDiagram) (i : ℕ) : 0 < μ.rowLen i ↔ i < μ.colLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

lemma rowLen_eq_zero (μ : YoungDiagram) {i : ℕ} (h : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  have := (rowLen_pos_iff μ i).not.2 (by omega)
  omega

lemma rowLen_le_rowLen_zero (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.rowLen 0 :=
  μ.rowLen_anti 0 i (Nat.zero_le _)

def Addable (a : ℕ → ℕ) (i : ℕ) : Prop := ∀ k, i = k + 1 → a i < a k

def addCell (μ : YoungDiagram) (i : ℕ) (hi : Addable μ.rowLen i) : YoungDiagram where
  cells := insert (i, μ.rowLen i) μ.cells
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha ⊢
    rcases ha with ha | ha
    · subst ha
      obtain ⟨h1, h2⟩ := hba
      rcases b with ⟨b1, b2⟩
      simp only at h1 h2
      by_cases hb : (b1, b2) = (i, μ.rowLen i)
      · exact Or.inl hb
      right
      rcases Nat.lt_or_ge b1 i with hlt | hge
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hk := hi k rfl
        have : (k, b2) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
        exact μ.up_left_mem (by omega) le_rfl this
      · have hb1 : b1 = i := by omega
        subst hb1
        have : b2 < μ.rowLen b1 := by
          rcases Nat.lt_or_ge b2 (μ.rowLen b1) with h | h
          · exact h
          · exact absurd (by rw [show b2 = μ.rowLen b1 by omega]) hb
        exact YoungDiagram.mem_iff_lt_rowLen.2 this
    · exact Or.inr (μ.isLowerSet hba ha)

lemma mem_addCell {μ : YoungDiagram} {i : ℕ} {hi : Addable μ.rowLen i} {c : ℕ × ℕ} :
    c ∈ addCell μ i hi ↔ c = (i, μ.rowLen i) ∨ c ∈ μ := by
  change c ∈ insert (i, μ.rowLen i) μ.cells ↔ _
  rw [Finset.mem_insert]; rfl

lemma rowLen_addCell (μ : YoungDiagram) (i : ℕ) (hi : Addable μ.rowLen i) (j : ℕ) :
    (addCell μ i hi).rowLen j = μ.rowLen j + if j = i then 1 else 0 := by
  apply rowLen_eq_of
  intro k
  rw [mem_addCell, YoungDiagram.mem_iff_lt_rowLen]
  split_ifs with h
  · subst h; simp only [Prod.mk.injEq, true_and]; omega
  · simp [h]

lemma notMem_addCell_cell (μ : YoungDiagram) (i : ℕ) : (i, μ.rowLen i) ∉ μ := by
  rw [YoungDiagram.mem_iff_lt_rowLen]; omega

lemma card_addCell (μ : YoungDiagram) (i : ℕ) (hi : Addable μ.rowLen i) :
    (addCell μ i hi).card = μ.card + 1 := by
  change (insert (i, μ.rowLen i) μ.cells).card = μ.cells.card + 1
  rw [Finset.card_insert_of_notMem]
  exact notMem_addCell_cell μ i

lemma le_addCell (μ : YoungDiagram) (i : ℕ) (hi : Addable μ.rowLen i) : μ ≤ addCell μ i hi := by
  intro c hc
  exact mem_addCell.2 (Or.inr hc)

def removeCell (κ : YoungDiagram) (i : ℕ) (hi : κ.rowLen (i+1) < κ.rowLen i) : YoungDiagram where
  cells := κ.cells.erase (i, κ.rowLen i - 1)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha ⊢
    refine ⟨κ.isLowerSet hba ha.1, ?_⟩
    rintro rfl
    rcases a with ⟨a1, a2⟩
    obtain ⟨h1, h2⟩ := hba
    simp only at h1 h2
    have ha1 := YoungDiagram.mem_iff_lt_rowLen.1 ha.1
    rcases Nat.lt_or_ge i a1 with hlt | hge
    · have := κ.rowLen_anti (i+1) a1 hlt
      omega
    · have : a1 = i := by omega
      subst this
      exact ha.2 (by rw [show a2 = κ.rowLen a1 - 1 by omega])

lemma mem_removeCell {κ : YoungDiagram} {i : ℕ} {hi : κ.rowLen (i+1) < κ.rowLen i} {c : ℕ × ℕ} :
    c ∈ removeCell κ i hi ↔ c ≠ (i, κ.rowLen i - 1) ∧ c ∈ κ := by
  change c ∈ κ.cells.erase (i, κ.rowLen i - 1) ↔ _
  rw [Finset.mem_erase]; rfl

lemma rowLen_removeCell (κ : YoungDiagram) (i : ℕ) (hi : κ.rowLen (i+1) < κ.rowLen i) (j : ℕ) :
    (removeCell κ i hi).rowLen j = κ.rowLen j - if j = i then 1 else 0 := by
  apply rowLen_eq_of
  intro k
  rw [mem_removeCell, YoungDiagram.mem_iff_lt_rowLen]
  split_ifs with h
  · subst h; simp only [ne_eq, Prod.mk.injEq, true_and]; omega
  · simp [h]

lemma card_removeCell (κ : YoungDiagram) (i : ℕ) (hi : κ.rowLen (i+1) < κ.rowLen i) :
    (removeCell κ i hi).card + 1 = κ.card := by
  change (κ.cells.erase (i, κ.rowLen i - 1)).card + 1 = κ.cells.card
  apply Finset.card_erase_add_one
  change (i, κ.rowLen i - 1) ∈ κ
  rw [YoungDiagram.mem_iff_lt_rowLen]; omega

lemma removeCell_le (κ : YoungDiagram) (i : ℕ) (hi : κ.rowLen (i+1) < κ.rowLen i) :
    removeCell κ i hi ≤ κ := by
  intro c hc
  exact (mem_removeCell.1 hc).2

lemma card_eq (μ : YoungDiagram) : μ.card = μ.cells.card := rfl

/-- every one-cell extension is an `addCell`. -/
lemma up_cases {lam mu : YoungDiagram} (hle : lam ≤ mu) (hc : mu.card = lam.card + 1) :
    ∃ i, ∃ hi : Addable lam.rowLen i, mu = addCell lam i hi := by
  obtain ⟨c, hcn, hins⟩ := Finset.exists_eq_insert_iff.2
    ⟨fun x hx => hle hx, by rw [← card_eq, ← card_eq, hc]⟩
  rcases c with ⟨i, j⟩
  have hcm : (i, j) ∈ mu := by
    change (i, j) ∈ mu.cells; rw [← hins]; exact Finset.mem_insert_self _ _
  have hmem : ∀ x, x ∈ mu ↔ x = (i, j) ∨ x ∈ lam := by
    intro x; change x ∈ mu.cells ↔ _; rw [← hins, Finset.mem_insert]; rfl
  have hj : j = lam.rowLen i := by
    apply le_antisymm
    · by_contra h
      have : (i, lam.rowLen i) ∈ mu := mu.up_left_mem le_rfl (by omega) hcm
      rcases (hmem _).1 this with h1 | h1
      · simp at h1; omega
      · exact notMem_addCell_cell lam i h1
    · by_contra h
      exact hcn (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
  subst hj
  have hi : Addable lam.rowLen i := by
    intro k hk
    subst hk
    have : (k, lam.rowLen (k+1)) ∈ mu := mu.up_left_mem (by omega) le_rfl hcm
    rcases (hmem _).1 this with h1 | h1
    · simp at h1
    · exact YoungDiagram.mem_iff_lt_rowLen.1 h1
  refine ⟨i, hi, SetLike.ext fun x => ?_⟩
  rw [hmem, mem_addCell]

lemma down_cases {nu kap : YoungDiagram} (hle : nu ≤ kap) (hc : nu.card + 1 = kap.card) :
    ∃ i, ∃ hi : kap.rowLen (i+1) < kap.rowLen i, nu = removeCell kap i hi := by
  obtain ⟨c, hcn, hins⟩ := Finset.exists_eq_insert_iff.2
    ⟨fun x hx => hle hx, by rw [← card_eq, ← card_eq, hc]⟩
  rcases c with ⟨i, j⟩
  have hmem : ∀ x, x ∈ kap ↔ x = (i, j) ∨ x ∈ nu := by
    intro x; change x ∈ kap.cells ↔ _; rw [← hins, Finset.mem_insert]; rfl
  have hcm : (i, j) ∈ kap := (hmem _).2 (Or.inl rfl)
  have hjlt := YoungDiagram.mem_iff_lt_rowLen.1 hcm
  have h1 : kap.rowLen i ≤ j + 1 := by
    by_contra h
    have : (i, j+1) ∈ kap := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    rcases (hmem _).1 this with h2 | h2
    · simp at h2
    · exact hcn (nu.up_left_mem le_rfl (by omega) h2)
  have h2 : kap.rowLen (i+1) ≤ j := by
    by_contra h
    have : (i+1, j) ∈ kap := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    rcases (hmem _).1 this with h3 | h3
    · simp at h3
    · exact hcn (nu.up_left_mem (by omega) le_rfl h3)
  have hi : kap.rowLen (i+1) < kap.rowLen i := by omega
  refine ⟨i, hi, SetLike.ext fun x => ?_⟩
  rw [mem_removeCell, hmem]
  have hj : j = kap.rowLen i - 1 := by omega
  subst hj
  constructor
  · intro hx
    refine ⟨?_, Or.inr hx⟩
    rintro rfl; exact hcn hx
  · rintro ⟨hne, hx⟩
    rcases hx with hx | hx
    · exact absurd hx hne
    · exact hx

/-- the arithmetic core of the local commutation identity. -/
lemma local_count (a b : ℕ → ℕ) (ha : Antitone a) (hb : Antitone b) (N : ℕ) (hN : 1 ≤ N)
    (hbN : b (N-1) = 0) :
    ((Finset.range N).filter (fun i => Addable a i ∧
        ∀ j, a (j+1) + (if j+1 = i then 1 else 0) ≤ b j ∧ b j ≤ a j + (if j = i then 1 else 0))).card =
      (if ∀ j, a (j+1) ≤ b j ∧ b j ≤ a j then 1 else 0) +
      ((Finset.range N).filter (fun i => b (i+1) < b i ∧
        ∀ j, a (j+1) ≤ b j - (if j = i then 1 else 0) ∧ b j - (if j = i then 1 else 0) ≤ a j)).card := by
  have hbpos : ∀ k, 0 < b k → k + 1 < N := by
    intro k hk
    by_contra h
    have := hb (show N - 1 ≤ k by omega)
    omega
  split_ifs with hC
  · -- case C
    rw [add_comm]
    have hset : ((Finset.range N).filter (fun i => Addable a i ∧
        ∀ j, a (j+1) + (if j+1 = i then 1 else 0) ≤ b j ∧ b j ≤ a j + (if j = i then 1 else 0))) =
        insert 0 (((Finset.range N).filter (fun i => b (i+1) < b i ∧
        ∀ j, a (j+1) ≤ b j - (if j = i then 1 else 0) ∧ b j - (if j = i then 1 else 0) ≤ a j)).image
          (fun k => k + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hiN, hadd, hA⟩
        rcases i with _ | k
        · exact Or.inl rfl
        · right
          refine ⟨k, ⟨by omega, ?_, ?_⟩, rfl⟩
          · have h1 := hA k; have h2 := hC (k+1); simp at h1; omega
          · intro j
            have h1 := hA j; have h2 := hC j
            split_ifs at h1 ⊢ with e1 e2 e2 <;> omega
      · rintro (rfl | ⟨k, ⟨hkN, hlt, hB⟩, rfl⟩)
        · refine ⟨hN, ?_, ?_⟩
          · intro k hk; omega
          · intro j; have := hC j; simp; omega
        · have hk : a (k+1) + 1 ≤ b k ∧ b k ≤ a k + 1 := by
            have := hB k; simp only [if_true] at this; omega
          refine ⟨hbpos k (by omega), ?_, ?_⟩
          · intro k' hk'
            have : k' = k := by omega
            subst this; have := hC k'; omega
          · intro j
            have h2 := hC j
            by_cases e : j = k
            · subst e; simp; omega
            · have e' : ¬ j = k + 1 ∨ True := Or.inr trivial
              split_ifs <;> omega
    rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective 1)]
    simp
  · -- case not C
    simp only [zero_add]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    constructor
    · rintro ⟨hadd, hA⟩
      have hbi : b i = a i + 1 := by
        by_contra hne
        apply hC
        intro j
        have h1 := hA j
        constructor
        · split_ifs at h1 <;> omega
        · by_cases e : j = i
          · subst e; simp at h1; omega
          · simp [e] at h1; omega
      have hai := ha (show i ≤ i + 1 by omega)
      have h1 := hA (i+1)
      simp only [show ¬ (i+1+1 = i) by omega, show ¬ (i+1 = i) by omega, if_false, add_zero] at h1
      refine ⟨by omega, ?_⟩
      intro j
      have h2 := hA j
      by_cases e : j = i
      · subst e; simp; omega
      · simp only [e, if_false] at h2 ⊢
        constructor
        · split_ifs at h2 <;> omega
        · omega
    · rintro ⟨hlt, hB⟩
      have hbi : b i = a i + 1 := by
        by_contra hne
        apply hC
        intro j
        have h1 := hB j
        by_cases e : j = i
        · subst e; simp at h1; omega
        · simp [e] at h1; omega
      refine ⟨?_, ?_⟩
      · intro k hk
        subst hk
        have h1 := hB k
        simp at h1
        have := hb (show k ≤ k + 1 by omega)
        omega
      · intro j
        have h2 := hB j
        by_cases e : j = i
        · subst e
          simp only [if_true] at h2 ⊢
          have : ¬ (j + 1 = j) := by omega
          simp only [this, if_false]
          omega
        · simp only [e, if_false] at h2 ⊢
          refine ⟨?_, by omega⟩
          split_ifs with e2
          · subst e2
            have := hb (show j ≤ j + 1 by omega); omega
          · omega



lemma colLen_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.colLen 0 ≤ ν.colLen 0 := by
  by_contra hc
  have : (ν.colLen 0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  have := YoungDiagram.mem_iff_lt_colLen.1 (h this)
  omega

lemma rowLen_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  by_contra hc
  have : (i, ν.rowLen i) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  have := YoungDiagram.mem_iff_lt_rowLen.1 (h this)
  omega

lemma mem_diagramsInBox' {h w : ℕ} {L : YoungDiagram} :
    L ∈ diagramsInBox h w ↔ L.colLen 0 ≤ h ∧ L.rowLen 0 ≤ w := by
  rw [mem_diagramsInBox]
  constructor
  · intro H
    constructor
    · by_contra hc
      have := (H (L.colLen 0 - 1, 0) (YoungDiagram.mem_iff_lt_colLen.2 (by omega))).1
      omega
    · by_contra hc
      have := (H (0, L.rowLen 0 - 1) (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))).2
      omega
  · rintro ⟨h1, h2⟩ ⟨i, j⟩ hc
    have a1 := YoungDiagram.mem_iff_lt_colLen.1 hc
    have a2 := YoungDiagram.mem_iff_lt_rowLen.1 hc
    have b1 := L.colLen_anti 0 j (Nat.zero_le _)
    have b2 := L.rowLen_anti 0 i (Nat.zero_le _)
    exact ⟨by omega, by omega⟩

lemma rowLen_zero_le_card (L : YoungDiagram) : L.rowLen 0 ≤ L.card := by
  rw [L.rowLen_eq_card, card_eq]
  exact Finset.card_filter_le _ _

lemma colLen_zero_le_card (L : YoungDiagram) : L.colLen 0 ≤ L.card := by
  rw [L.colLen_eq_card, card_eq]
  exact Finset.card_filter_le _ _

lemma mem_partitions {n d : ℕ} {L : YoungDiagram} :
    L ∈ partitions n d ↔ L.card = n ∧ height L ≤ d := by
  unfold partitions height
  rw [Finset.mem_filter, mem_diagramsInBox']
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
  · rintro ⟨h1, h2⟩
    have := rowLen_zero_le_card L
    exact ⟨⟨h2, by omega⟩, h1⟩

lemma Interlaces.rowLen_zero {M L : YoungDiagram} (h : Interlaces M L) : M.rowLen 0 ≤ L.rowLen 0 :=
  (h 0).2

lemma mem_branches {d : ℕ} {M L : YoungDiagram} :
    M ∈ branches d L ↔ height M ≤ d ∧ Interlaces M L := by
  unfold branches height
  rw [Finset.mem_filter, mem_diagramsInBox']
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, Interlaces.rowLen_zero h2⟩, h2⟩

/-- diagrams obtained by adding one cell. -/
def Up (lam : YoungDiagram) : Finset YoungDiagram :=
  (diagramsInBox (lam.colLen 0 + 1) (lam.rowLen 0 + 1)).filter
    (fun mu => lam ≤ mu ∧ mu.card = lam.card + 1)

/-- diagrams obtained by removing one cell. -/
def Down (kap : YoungDiagram) : Finset YoungDiagram :=
  (diagramsInBox (kap.colLen 0) (kap.rowLen 0)).filter
    (fun nu => nu ≤ kap ∧ nu.card + 1 = kap.card)

lemma addable_lt {μ : YoungDiagram} {i : ℕ} (hi : Addable μ.rowLen i) : i ≤ μ.colLen 0 := by
  rcases i with _ | k
  · omega
  · have := hi k rfl
    have := (rowLen_pos_iff μ k).1 (by omega)
    omega

lemma colLen_addCell (μ : YoungDiagram) (i : ℕ) (hi : Addable μ.rowLen i) :
    (addCell μ i hi).colLen 0 ≤ μ.colLen 0 + 1 := by
  by_contra hc
  have h1 : 0 < (addCell μ i hi).rowLen (μ.colLen 0 + 1) :=
    (rowLen_pos_iff _ _).2 (by omega)
  rw [rowLen_addCell, rowLen_eq_zero μ (by omega)] at h1
  have := addable_lt hi
  split_ifs at h1 with e <;> omega

lemma mem_Up {lam mu : YoungDiagram} : mu ∈ Up lam ↔ lam ≤ mu ∧ mu.card = lam.card + 1 := by
  unfold Up
  rw [Finset.mem_filter, mem_diagramsInBox']
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := up_cases h1 h2
    refine ⟨colLen_addCell lam i hi, ?_⟩
    rw [rowLen_addCell]; split_ifs <;> omega

lemma mem_Down {kap nu : YoungDiagram} : nu ∈ Down kap ↔ nu ≤ kap ∧ nu.card + 1 = kap.card := by
  unfold Down
  rw [Finset.mem_filter, mem_diagramsInBox']
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    exact ⟨⟨colLen_le_of_le h1, rowLen_le_of_le h1 0⟩, h1, h2⟩

lemma mem_Down_iff_mem_Up {kap nu : YoungDiagram} : nu ∈ Down kap ↔ kap ∈ Up nu := by
  rw [mem_Down, mem_Up]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma rowLen_zero_of_mem_Up {lam mu : YoungDiagram} (h : mu ∈ Up lam) :
    mu.rowLen 0 ≤ lam.rowLen 0 + 1 := by
  obtain ⟨h1, h2⟩ := mem_Up.1 h
  obtain ⟨i, hi, rfl⟩ := up_cases h1 h2
  rw [rowLen_addCell]; split_ifs <;> omega

lemma card_pos_of_mem_Up {lam mu : YoungDiagram} (h : mu ∈ Up lam) : 0 < mu.card := by
  have := (mem_Up.1 h).2; omega

/-- the diagram-level local commutation identity. -/
lemma local_identity (lam kap : YoungDiagram) :
    ((Up lam).filter (fun mu => Interlaces kap mu)).card =
      (if Interlaces kap lam then 1 else 0) +
      ((Down kap).filter (fun nu => Interlaces nu lam)).card := by
  set N := lam.colLen 0 + kap.colLen 0 + 2 with hN
  have key := local_count lam.rowLen kap.rowLen
    (fun x y h => lam.rowLen_anti x y h) (fun x y h => kap.rowLen_anti x y h) N (by omega)
    (rowLen_eq_zero kap (by omega))
  have e1 : ((Up lam).filter (fun mu => Interlaces kap mu)).card =
      ((Finset.range N).filter (fun i => Addable lam.rowLen i ∧
        ∀ j, lam.rowLen (j+1) + (if j+1 = i then 1 else 0) ≤ kap.rowLen j ∧
          kap.rowLen j ≤ lam.rowLen j + (if j = i then 1 else 0))).card := by
    symm
    apply Finset.card_bij (fun i hi => addCell lam i (Finset.mem_filter.1 hi).2.1)
    · intro i hi
      obtain ⟨_, hadd, hA⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_filter, mem_Up]
      refine ⟨⟨le_addCell _ _ _, card_addCell _ _ _⟩, ?_⟩
      intro j
      rw [rowLen_addCell, rowLen_addCell]
      exact hA j
    · intro i hi i' hi' he
      have := congrArg (fun m : YoungDiagram => m.rowLen i) he
      simp only [rowLen_addCell, if_true] at this
      by_contra hne
      rw [if_neg hne] at this
      omega
    · intro mu hmu
      obtain ⟨hmu1, hint⟩ := Finset.mem_filter.1 hmu
      obtain ⟨h1, h2⟩ := mem_Up.1 hmu1
      obtain ⟨i, hi, rfl⟩ := up_cases h1 h2
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := addable_lt hi; omega, hi, ?_⟩
      intro j
      have := hint j
      rw [rowLen_addCell, rowLen_addCell] at this
      exact this
  have e2 : ((Down kap).filter (fun nu => Interlaces nu lam)).card =
      ((Finset.range N).filter (fun i => kap.rowLen (i+1) < kap.rowLen i ∧
        ∀ j, lam.rowLen (j+1) ≤ kap.rowLen j - (if j = i then 1 else 0) ∧
          kap.rowLen j - (if j = i then 1 else 0) ≤ lam.rowLen j)).card := by
    symm
    apply Finset.card_bij (fun i hi => removeCell kap i (Finset.mem_filter.1 hi).2.1)
    · intro i hi
      obtain ⟨_, hlt, hB⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_filter, mem_Down]
      refine ⟨⟨removeCell_le _ _ _, card_removeCell _ _ _⟩, ?_⟩
      intro j
      rw [rowLen_removeCell]
      exact hB j
    · intro i hi i' hi' he
      have hlt := (Finset.mem_filter.1 hi).2.1
      have := congrArg (fun m : YoungDiagram => m.rowLen i) he
      simp only [rowLen_removeCell, if_true] at this
      by_contra hne
      rw [if_neg hne] at this
      omega
    · intro nu hnu
      obtain ⟨hnu1, hint⟩ := Finset.mem_filter.1 hnu
      obtain ⟨h1, h2⟩ := mem_Down.1 hnu1
      obtain ⟨i, hi, rfl⟩ := down_cases h1 h2
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hi, ?_⟩
      · have := (rowLen_pos_iff kap i).1 (by omega); omega
      · intro j
        have := hint j
        rw [rowLen_removeCell] at this
        exact this
  rw [e1, e2, key]
  rfl



/-! ### Base cases -/

lemma card_bot : (⊥ : YoungDiagram).card = 0 := by
  rw [card_eq, YoungDiagram.cells_bot]; rfl

lemma colLen_bot : (⊥ : YoungDiagram).colLen 0 = 0 := by
  by_contra h
  exact YoungDiagram.notMem_bot (0, 0) (YoungDiagram.mem_iff_lt_colLen.2 (by omega))

lemma eq_bot_of_card {L : YoungDiagram} (h : L.card = 0) : L = ⊥ := by
  rw [card_eq, Finset.card_eq_zero] at h
  apply SetLike.ext
  intro c
  constructor
  · intro hc
    have : c ∈ L.cells := hc
    rw [h] at this; simp at this
  · intro hc; exact absurd hc (YoungDiagram.notMem_bot c)

lemma partitions_zero (r : ℕ) : partitions 0 r = {(⊥ : YoungDiagram)} := by
  ext L
  rw [mem_partitions, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩; exact eq_bot_of_card h
  · rintro rfl
    refine ⟨card_bot, ?_⟩
    unfold height; rw [colLen_bot]; omega

lemma schurCount_bot (r : ℕ) : schurCount ⊥ r = 1 := by
  unfold schurCount
  rw [Fintype.card_eq_one_iff]
  have hE : ∀ c : Cell ⊥, False := fun c => YoungDiagram.notMem_bot c.1 c.2
  refine ⟨⟨fun c => (hE c).elim, fun a => (hE a).elim, fun a => (hE a).elim⟩, ?_⟩
  intro y
  apply Subtype.ext
  funext c
  exact (hE c).elim

lemma spechtDim_bot : spechtDim ⊥ = 1 := by
  unfold spechtDim
  rw [Fintype.card_eq_one_iff]
  have hE : ∀ c : Cell ⊥, False := fun c => YoungDiagram.notMem_bot c.1 c.2
  have hF : ∀ x : Fin (⊥ : YoungDiagram).card, False := fun x => by
    have h0 := card_bot; have := x.isLt; omega
  refine ⟨⟨fun c => (hE c).elim, ⟨fun a => (hE a).elim, fun x => (hF x).elim⟩,
    fun a => (hE a).elim, fun a => (hE a).elim⟩, ?_⟩
  intro y
  apply Subtype.ext
  funext c
  exact (hE c).elim

lemma schurCount_zero_of_pos {L : YoungDiagram} (h : 0 < L.card) : schurCount L 0 = 0 := by
  unfold schurCount
  rw [Fintype.card_eq_zero_iff]
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  exact ⟨fun T => (T.1 ⟨c, hc⟩).elim0⟩

/-! ### Semistandard tableaux -/

lemma ssyt_mono {L : YoungDiagram} {t : ℕ} {T : Cell L → Fin t} (hT : IsSSYT L t T)
    (a b : Cell L) (hab : a.1 ≤ b.1) : T a ≤ T b := by
  obtain ⟨⟨i, j⟩, ha⟩ := a
  obtain ⟨⟨i', j'⟩, hb⟩ := b
  obtain ⟨h1, h2⟩ := hab
  simp only at h1 h2
  have hm : (i, j') ∈ L.cells := L.up_left_mem h1 le_rfl hb
  have e1 : T ⟨(i, j), ha⟩ ≤ T ⟨(i, j'), hm⟩ := hT.1 _ _ rfl h2
  rcases h1.lt_or_eq with h | h
  · exact e1.trans (hT.2 ⟨(i, j'), hm⟩ ⟨(i', j'), hb⟩ rfl h).le
  · subst h; exact e1

lemma ssyt_row_le {L : YoungDiagram} {t : ℕ} {T : Cell L → Fin t} (hT : IsSSYT L t T) :
    ∀ (i j : ℕ) (h : (i, j) ∈ L.cells), i ≤ (T ⟨(i, j), h⟩).val := by
  intro i
  induction i with
  | zero => intros; omega
  | succ k ih =>
    intro j h
    have hm : (k, j) ∈ L.cells := L.up_left_mem (by omega) le_rfl h
    have h1 := ih j hm
    have h2 : T ⟨(k, j), hm⟩ < T ⟨(k+1, j), h⟩ := hT.2 _ _ rfl (by simp)
    rw [Fin.lt_def] at h2
    omega

lemma schurCount_eq_zero_of_height {L : YoungDiagram} {r : ℕ} (h : r < height L) :
    schurCount L r = 0 := by
  unfold schurCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun T => ?_⟩
  have hm : (r, 0) ∈ L.cells := YoungDiagram.mem_iff_lt_colLen.2 h
  have h1 := ssyt_row_le T.2 r 0 hm
  have h2 := (T.1 ⟨(r, 0), hm⟩).isLt
  omega

lemma height_le_of_schurCount_ne_zero {L : YoungDiagram} {r : ℕ} (h : schurCount L r ≠ 0) :
    height L ≤ r := by
  by_contra hc
  exact h (schurCount_eq_zero_of_height (by omega))

/-! ### The part of a monotone tableau below a threshold -/

def lowPart (L : YoungDiagram) {s : ℕ} (T : Cell L → Fin s) (thr : ℕ)
    (hT : ∀ a b : Cell L, a.1 ≤ b.1 → T a ≤ T b) : YoungDiagram where
  cells := L.cells.filter (fun c => ∃ h : c ∈ L.cells, (T ⟨c, h⟩).val < thr)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨haL, h, hlt⟩ := ha
    have hbL : b ∈ L.cells := L.isLowerSet hba haL
    refine ⟨hbL, hbL, ?_⟩
    have := hT ⟨b, hbL⟩ ⟨a, h⟩ hba
    rw [Fin.le_def] at this
    omega

lemma mem_lowPart {L : YoungDiagram} {s : ℕ} {T : Cell L → Fin s} {thr : ℕ}
    {hT : ∀ a b : Cell L, a.1 ≤ b.1 → T a ≤ T b} {c : ℕ × ℕ} :
    c ∈ lowPart L T thr hT ↔ ∃ h : c ∈ L.cells, (T ⟨c, h⟩).val < thr := by
  change c ∈ L.cells.filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h.1, h⟩

lemma lowPart_le {L : YoungDiagram} {s : ℕ} {T : Cell L → Fin s} {thr : ℕ}
    {hT : ∀ a b : Cell L, a.1 ≤ b.1 → T a ≤ T b} : lowPart L T thr hT ≤ L := by
  intro c hc
  exact (mem_lowPart.1 hc).1

lemma le_of_interlaces {M L : YoungDiagram} (h : Interlaces M L) : M ≤ L := by
  intro c hc
  rcases c with ⟨i, j⟩
  have := YoungDiagram.mem_iff_lt_rowLen.1 hc
  exact YoungDiagram.mem_iff_lt_rowLen.2 (lt_of_lt_of_le this (h i).2)

/-! ### Branching rule for semistandard tableaux -/

def ssytLow (L : YoungDiagram) (r : ℕ) (T : {T : Cell L → Fin (r+1) // IsSSYT L (r+1) T}) :
    YoungDiagram :=
  lowPart L T.1 r (fun a b h => ssyt_mono T.2 a b h)

lemma ssytLow_mem (L : YoungDiagram) (r : ℕ) (T : {T : Cell L → Fin (r+1) // IsSSYT L (r+1) T}) :
    ssytLow L r T ∈ branches r L := by
  rw [mem_branches]
  constructor
  · unfold height
    by_contra hc
    have hm : (r, 0) ∈ ssytLow L r T := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    obtain ⟨h, hlt⟩ := mem_lowPart.1 hm
    have := ssyt_row_le T.2 r 0 h
    omega
  · intro i
    refine ⟨?_, rowLen_le_of_le lowPart_le i⟩
    by_contra hc
    set j := (ssytLow L r T).rowLen i
    have h1 : (i+1, j) ∈ L.cells := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    have h0 : (i, j) ∈ L.cells := L.up_left_mem (by omega) le_rfl h1
    have h2 : T.1 ⟨(i, j), h0⟩ < T.1 ⟨(i+1, j), h1⟩ := T.2.2 _ _ rfl (by simp)
    have h3 := (T.1 ⟨(i+1, j), h1⟩).isLt
    rw [Fin.lt_def] at h2
    have : (i, j) ∈ ssytLow L r T := mem_lowPart.2 ⟨h0, by omega⟩
    have := YoungDiagram.mem_iff_lt_rowLen.1 this
    omega

def ssytFiberEquiv (L M : YoungDiagram) (r : ℕ) (hM : Interlaces M L) :
    {T : {T : Cell L → Fin (r+1) // IsSSYT L (r+1) T} // ssytLow L r T = M} ≃
      {S : Cell M → Fin r // IsSSYT M r S} where
  toFun T := ⟨fun c => ⟨(T.1.1 ⟨c.1, le_of_interlaces hM c.2⟩).val, by
      have hc : c.1 ∈ ssytLow L r T.1 := by rw [T.2]; exact c.2
      obtain ⟨h, hlt⟩ := mem_lowPart.1 hc
      exact hlt⟩, by
      constructor
      · intro a b h1 h2
        rw [Fin.le_def]
        have := T.1.2.1 ⟨a.1, le_of_interlaces hM a.2⟩ ⟨b.1, le_of_interlaces hM b.2⟩ h1 h2
        rw [Fin.le_def] at this
        exact this
      · intro a b h1 h2
        rw [Fin.lt_def]
        have := T.1.2.2 ⟨a.1, le_of_interlaces hM a.2⟩ ⟨b.1, le_of_interlaces hM b.2⟩ h1 h2
        rw [Fin.lt_def] at this
        exact this⟩
  invFun S := ⟨⟨fun c => if h : c.1 ∈ M then Fin.castSucc (S.1 ⟨c.1, h⟩) else Fin.last r, by
      constructor
      · intro a b h1 h2
        beta_reduce
        by_cases hb : b.1 ∈ M
        · have ha : a.1 ∈ M := M.isLowerSet (show a.1 ≤ b.1 from ⟨le_of_eq h1, h2⟩) hb
          rw [dif_pos ha, dif_pos hb, Fin.castSucc_le_castSucc_iff]
          exact S.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ h1 h2
        · rw [dif_neg hb]; exact Fin.le_last _
      · intro a b h1 h2
        beta_reduce
        by_cases hb : b.1 ∈ M
        · have ha : a.1 ∈ M := M.isLowerSet (show a.1 ≤ b.1 from ⟨h2.le, le_of_eq h1⟩) hb
          rw [dif_pos ha, dif_pos hb, Fin.castSucc_lt_castSucc_iff]
          exact S.2.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ h1 h2
        · have ha : a.1 ∈ M := by
            obtain ⟨⟨i, j⟩, ha⟩ := a
            obtain ⟨⟨i', j'⟩, hbL⟩ := b
            simp only at h1 h2
            subst h1
            have h3 : (i+1, j) ∈ L.cells := L.up_left_mem (by omega) le_rfl hbL
            have h4 := YoungDiagram.mem_iff_lt_rowLen.1 h3
            exact YoungDiagram.mem_iff_lt_rowLen.2 (lt_of_lt_of_le h4 (hM i).1)
          rw [dif_pos ha, dif_neg hb]
          exact Fin.castSucc_lt_last _⟩, by
      apply SetLike.ext
      intro c
      rw [ssytLow, mem_lowPart]
      constructor
      · rintro ⟨h, hlt⟩
        by_contra hc
        simp only [dif_neg hc, Fin.val_last] at hlt
        omega
      · intro hc
        refine ⟨le_of_interlaces hM hc, ?_⟩
        simp only [dif_pos hc, Fin.val_castSucc]
        exact (S.1 ⟨c, hc⟩).isLt⟩
  left_inv T := by
    apply Subtype.ext; apply Subtype.ext
    funext c
    simp only
    by_cases h : c.1 ∈ M
    · rw [dif_pos h]; apply Fin.ext; simp
    · rw [dif_neg h]
      apply Fin.ext
      have hc : c.1 ∉ ssytLow L r T.1 := by rw [T.2]; exact h
      rw [ssytLow, mem_lowPart] at hc
      have h1 : ¬ (T.1.1 c).val < r := fun hlt => hc ⟨c.2, hlt⟩
      have h2 := (T.1.1 c).isLt
      simp only [Fin.val_last]
      omega
  right_inv S := by
    apply Subtype.ext
    funext c
    simp only
    apply Fin.ext; simp

lemma schurCount_succ (L : YoungDiagram) (r : ℕ) :
    schurCount L (r+1) = ∑ M ∈ branches r L, schurCount M r := by
  rw [schurCount, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := ssytLow L r) (t := branches r L)
      (fun T _ => ssytLow_mem L r T)]
  apply Finset.sum_congr rfl
  intro M hM
  rw [← Fintype.card_subtype, schurCount]
  exact Fintype.card_congr (ssytFiberEquiv L M r (mem_branches.1 hM).2)



/-! ### Standard tableaux: removing the largest entry -/

def IsSYT (L : YoungDiagram) (T : Cell L → Fin L.card) : Prop :=
  Function.Bijective T ∧
    (∀ a b : Cell L, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
    (∀ a b : Cell L, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)

lemma spechtDim_eq (L : YoungDiagram) : spechtDim L = Fintype.card {T // IsSYT L T} :=
  Fintype.card_congr (Equiv.refl _)

lemma syt_mono {L : YoungDiagram} {T : Cell L → Fin L.card} (hT : IsSYT L T)
    (a b : Cell L) (hab : a.1 ≤ b.1) : T a ≤ T b := by
  obtain ⟨⟨i, j⟩, ha⟩ := a
  obtain ⟨⟨i', j'⟩, hb⟩ := b
  obtain ⟨h1, h2⟩ := hab
  simp only at h1 h2
  have hm : (i, j') ∈ L.cells := L.up_left_mem h1 le_rfl hb
  have e1 : T ⟨(i, j), ha⟩ ≤ T ⟨(i, j'), hm⟩ := by
    rcases h2.lt_or_eq with h | h
    · exact (hT.2.1 ⟨(i, j), ha⟩ ⟨(i, j'), hm⟩ rfl h).le
    · subst h; exact le_rfl
  rcases h1.lt_or_eq with h | h
  · exact e1.trans (hT.2.2 ⟨(i, j'), hm⟩ ⟨(i', j'), hb⟩ rfl h).le
  · subst h; exact e1

lemma card_cell (L : YoungDiagram) : Fintype.card (Cell L) = L.card := by
  rw [Fintype.card_coe]

def sytLow (L : YoungDiagram) (n : ℕ) (T : {T : Cell L → Fin L.card // IsSYT L T}) :
    YoungDiagram :=
  lowPart L T.1 n (fun a b h => syt_mono T.2 a b h)

lemma sytLow_mem {L : YoungDiagram} {n : ℕ} (hL : L.card = n + 1)
    (T : {T : Cell L → Fin L.card // IsSYT L T}) : sytLow L n T ∈ Down L := by
  rw [mem_Down]
  refine ⟨lowPart_le, ?_⟩
  obtain ⟨c0, hc0⟩ := T.2.1.2 ⟨n, by omega⟩
  have hfilt : L.cells.filter (fun c => ¬ ∃ h : c ∈ L.cells, (T.1 ⟨c, h⟩).val < n) = {c0.1} := by
    ext c
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hn⟩
      have h1 : ¬ (T.1 ⟨c, hc⟩).val < n := fun h => hn ⟨hc, h⟩
      have h2 := (T.1 ⟨c, hc⟩).isLt
      have h3 : T.1 ⟨c, hc⟩ = T.1 c0 := by rw [hc0]; apply Fin.ext; simp; omega
      have := T.2.1.1 h3
      rw [← this]
    · rintro rfl
      refine ⟨c0.2, ?_⟩
      rintro ⟨h, hlt⟩
      have : T.1 ⟨c0.1, h⟩ = T.1 c0 := rfl
      rw [this, hc0] at hlt
      simp at hlt
  have := Finset.card_filter_add_card_filter_not (s := L.cells)
    (fun c => ∃ h : c ∈ L.cells, (T.1 ⟨c, h⟩).val < n)
  rw [hfilt, Finset.card_singleton] at this
  rw [card_eq L]
  rw [← this]
  rfl

lemma down_uniq {K L : YoungDiagram} (hK : K ≤ L) (hc : K.card + 1 = L.card)
    {a b : ℕ × ℕ} (ha : a ∈ L) (ha' : a ∉ K) (hb : b ∈ L) (hb' : b ∉ K) : a = b := by
  have hsub : K.cells ⊆ L.cells := fun x hx => hK hx
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [← card_eq, ← card_eq] at h1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (L.cells \ K.cells).card = 1 by omega)
  have ma : a ∈ L.cells \ K.cells := Finset.mem_sdiff.2 ⟨ha, ha'⟩
  have mb : b ∈ L.cells \ K.cells := Finset.mem_sdiff.2 ⟨hb, hb'⟩
  rw [hx, Finset.mem_singleton] at ma mb
  rw [ma, mb]

def sytFiberEquiv (L K : YoungDiagram) (n : ℕ) (hL : L.card = n + 1) (hK : K ≤ L)
    (hc : K.card + 1 = L.card) :
    {T : {T : Cell L → Fin L.card // IsSYT L T} // sytLow L n T = K} ≃
      {S : Cell K → Fin K.card // IsSYT K S} where
  toFun T := ⟨fun c => ⟨(T.1.1 ⟨c.1, hK c.2⟩).val, by
      have hc' : c.1 ∈ sytLow L n T.1 := by rw [T.2]; exact c.2
      obtain ⟨h, hlt⟩ := mem_lowPart.1 hc'
      omega⟩, by
      refine ⟨?_, ?_, ?_⟩
      · rw [Fintype.bijective_iff_injective_and_card, card_cell, Fintype.card_fin]
        refine ⟨?_, rfl⟩
        intro a b hab
        simp only [Fin.mk.injEq] at hab
        have := T.1.2.1.1 (Fin.ext hab)
        apply Subtype.ext
        simpa using congrArg Subtype.val this
      · intro a b h1 h2
        rw [Fin.lt_def]
        have := T.1.2.2.1 ⟨a.1, hK a.2⟩ ⟨b.1, hK b.2⟩ h1 h2
        rw [Fin.lt_def] at this
        exact this
      · intro a b h1 h2
        rw [Fin.lt_def]
        have := T.1.2.2.2 ⟨a.1, hK a.2⟩ ⟨b.1, hK b.2⟩ h1 h2
        rw [Fin.lt_def] at this
        exact this⟩
  invFun S := ⟨⟨fun c => if h : c.1 ∈ K then ⟨(S.1 ⟨c.1, h⟩).val, by
        have := (S.1 ⟨c.1, h⟩).isLt; omega⟩ else ⟨n, by omega⟩, by
      refine ⟨?_, ?_, ?_⟩
      · rw [Fintype.bijective_iff_injective_and_card, card_cell, Fintype.card_fin]
        refine ⟨?_, rfl⟩
        intro a b hab
        beta_reduce at hab
        by_cases ha : a.1 ∈ K <;> by_cases hb : b.1 ∈ K
        · rw [dif_pos ha, dif_pos hb] at hab
          simp only [Fin.mk.injEq] at hab
          have := S.2.1.1 (Fin.ext hab)
          apply Subtype.ext
          simpa using congrArg Subtype.val this
        · rw [dif_pos ha, dif_neg hb] at hab
          simp only [Fin.mk.injEq] at hab
          have := (S.1 ⟨a.1, ha⟩).isLt
          omega
        · rw [dif_neg ha, dif_pos hb] at hab
          simp only [Fin.mk.injEq] at hab
          have := (S.1 ⟨b.1, hb⟩).isLt
          omega
        · exact Subtype.ext (down_uniq hK hc a.2 ha b.2 hb)
      · intro a b h1 h2
        beta_reduce
        by_cases hb : b.1 ∈ K
        · have ha : a.1 ∈ K := K.isLowerSet (show a.1 ≤ b.1 from ⟨le_of_eq h1, h2.le⟩) hb
          rw [dif_pos ha, dif_pos hb, Fin.lt_def]
          have := S.2.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ h1 h2
          rw [Fin.lt_def] at this
          exact this
        · have ha : a.1 ∈ K := by
            by_contra ha
            have := down_uniq hK hc a.2 ha b.2 hb
            rw [this] at h2; omega
          rw [dif_pos ha, dif_neg hb, Fin.lt_def]
          have := (S.1 ⟨a.1, ha⟩).isLt
          simp only
          omega
      · intro a b h1 h2
        beta_reduce
        by_cases hb : b.1 ∈ K
        · have ha : a.1 ∈ K := K.isLowerSet (show a.1 ≤ b.1 from ⟨h2.le, le_of_eq h1⟩) hb
          rw [dif_pos ha, dif_pos hb, Fin.lt_def]
          have := S.2.2.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ h1 h2
          rw [Fin.lt_def] at this
          exact this
        · have ha : a.1 ∈ K := by
            by_contra ha
            have := down_uniq hK hc a.2 ha b.2 hb
            rw [this] at h2; omega
          rw [dif_pos ha, dif_neg hb, Fin.lt_def]
          have := (S.1 ⟨a.1, ha⟩).isLt
          simp only
          omega⟩, by
      apply SetLike.ext
      intro c
      rw [sytLow, mem_lowPart]
      constructor
      · rintro ⟨h, hlt⟩
        by_contra hc'
        simp only [dif_neg hc'] at hlt
        omega
      · intro hc'
        refine ⟨hK hc', ?_⟩
        simp only [dif_pos hc']
        have := (S.1 ⟨c, hc'⟩).isLt
        omega⟩
  left_inv T := by
    apply Subtype.ext; apply Subtype.ext
    funext c
    simp only
    by_cases h : c.1 ∈ K
    · rw [dif_pos h]
    · rw [dif_neg h]
      apply Fin.ext
      have hc' : c.1 ∉ sytLow L n T.1 := by rw [T.2]; exact h
      rw [sytLow, mem_lowPart] at hc'
      have h1 : ¬ (T.1.1 c).val < n := fun hlt => hc' ⟨c.2, hlt⟩
      have h2 := (T.1.1 c).isLt
      simp only
      omega
  right_inv S := by
    apply Subtype.ext
    funext c
    have hc' : c.1 ∈ K := c.2
    apply Fin.ext
    simp only [dif_pos hc']

lemma spechtDim_succ {L : YoungDiagram} {n : ℕ} (hL : L.card = n + 1) :
    spechtDim L = ∑ K ∈ Down L, spechtDim K := by
  rw [spechtDim_eq, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := sytLow L n) (t := Down L)
      (fun T _ => sytLow_mem hL T)]
  apply Finset.sum_congr rfl
  intro K hK
  rw [← Fintype.card_subtype, spechtDim_eq]
  obtain ⟨h1, h2⟩ := mem_Down.1 hK
  exact Fintype.card_congr (sytFiberEquiv L K n hL h1 h2)



lemma sum_swap_count {α β : Type} (A : Finset α) (B : Finset β) (R : β → α → Prop)
    (g : β → ℕ) :
    ∑ x ∈ A, ∑ y ∈ B.filter (fun y => R y x), g y =
      ∑ y ∈ B, g y * (A.filter (fun x => R y x)).card := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma branches_eq_filter {r : ℕ} {lam mu : YoungDiagram} (h : mu.rowLen 0 ≤ lam.rowLen 0 + 1) :
    branches r mu = (diagramsInBox r (lam.rowLen 0 + 1)).filter (fun κ => Interlaces κ mu) := by
  ext κ
  rw [mem_branches, Finset.mem_filter, mem_diagramsInBox']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by have := Interlaces.rowLen_zero h2; omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

/-- Pieri rule for one box: `∑_{μ = λ + □} s_μ(1^r) = r s_λ(1^r)`. -/
lemma pieri (r : ℕ) : ∀ lam : YoungDiagram,
    ∑ mu ∈ Up lam, schurCount mu r = r * schurCount lam r := by
  induction r with
  | zero =>
    intro lam
    rw [zero_mul]
    apply Finset.sum_eq_zero
    intro mu hmu
    exact schurCount_zero_of_pos (card_pos_of_mem_Up hmu)
  | succ r ih =>
    intro lam
    set K0 := diagramsInBox r (lam.rowLen 0 + 1) with hK0
    have step1 : ∑ mu ∈ Up lam, schurCount mu (r+1) =
        ∑ κ ∈ K0, schurCount κ r * ((Up lam).filter (fun mu => Interlaces κ mu)).card := by
      rw [← sum_swap_count]
      apply Finset.sum_congr rfl
      intro mu hmu
      rw [schurCount_succ, branches_eq_filter (rowLen_zero_of_mem_Up hmu)]
    rw [step1]
    simp_rw [local_identity, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ κ ∈ K0, schurCount κ r * (if Interlaces κ lam then 1 else 0) =
        schurCount lam (r+1) := by
      rw [schurCount_succ, branches_eq_filter (Nat.le_succ (lam.rowLen 0)),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro κ _
      split_ifs <;> simp
    have e2 : ∑ κ ∈ K0, schurCount κ r * ((Down κ).filter (fun nu => Interlaces nu lam)).card =
        r * schurCount lam (r+1) := by
      have hc : ∀ κ ∈ K0, schurCount κ r * ((Down κ).filter (fun nu => Interlaces nu lam)).card =
          ∑ nu ∈ (Down κ).filter (fun nu => Interlaces nu lam), schurCount κ r := by
        intro κ _; rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hc]
      rw [Finset.sum_comm' (t' := branches r lam) (s' := fun nu => (Up nu).filter (fun κ => κ ∈ K0))]
      · rw [schurCount_succ, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro nu hnu
        rw [← ih nu]
        apply Finset.sum_filter_of_ne
        intro κ hκ hne
        rw [hK0, mem_diagramsInBox']
        refine ⟨height_le_of_schurCount_ne_zero hne, ?_⟩
        have := rowLen_zero_of_mem_Up hκ
        have := Interlaces.rowLen_zero (mem_branches.1 hnu).2
        omega
      · intro κ nu
        rw [Finset.mem_filter, mem_branches, Finset.mem_filter, ← mem_Down_iff_mem_Up]
        constructor
        · rintro ⟨hκ, hnu, hint⟩
          refine ⟨⟨hnu, hκ⟩, ?_, hint⟩
          have := colLen_le_of_le (mem_Down.1 hnu).1
          have := (mem_diagramsInBox'.1 hκ).1
          unfold height; omega
        · rintro ⟨⟨hnu, hκ⟩, _, hint⟩
          exact ⟨hκ, hnu, hint⟩
    rw [e1, e2]; ring

lemma main_nat (r n : ℕ) : ∑ L ∈ partitions n r, spechtDim L * schurCount L r = r ^ n := by
  induction n with
  | zero =>
    rw [partitions_zero, Finset.sum_singleton, spechtDim_bot, schurCount_bot]; simp
  | succ n ih =>
    have h1 : ∀ L ∈ partitions (n+1) r, spechtDim L * schurCount L r =
        ∑ K ∈ Down L, spechtDim K * schurCount L r := by
      intro L hL
      rw [spechtDim_succ (mem_partitions.1 hL).1, Finset.sum_mul]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm' (t' := partitions n r)
      (s' := fun K => (Up K).filter (fun L => height L ≤ r))]
    · have h2 : ∀ K ∈ partitions n r, ∑ L ∈ (Up K).filter (fun L => height L ≤ r),
          spechtDim K * schurCount L r = r * (spechtDim K * schurCount K r) := by
        intro K _
        rw [Finset.sum_filter_of_ne, ← Finset.mul_sum, pieri]
        · ring
        · intro L _ hne
          exact height_le_of_schurCount_ne_zero (right_ne_zero_of_mul hne)
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ih, pow_succ]; ring
    · intro L K
      rw [mem_partitions, mem_Down, Finset.mem_filter, mem_Up, mem_partitions]
      constructor
      · rintro ⟨⟨hc, hh⟩, hle, hcard⟩
        refine ⟨⟨⟨hle, by omega⟩, hh⟩, by omega, ?_⟩
        have := colLen_le_of_le hle
        unfold height at *; omega
      · rintro ⟨⟨⟨hle, hcard⟩, hh⟩, hc, _⟩
        exact ⟨⟨by omega, hh⟩, hle, by omega⟩



lemma addable_zero (μ : YoungDiagram) : Addable μ.rowLen 0 := fun k hk => absurd hk (by omega)

/-- the diagram with one more cell in the first row. -/
def top (μ : YoungDiagram) : YoungDiagram := addCell μ 0 (addable_zero μ)

lemma rowLen_top (μ : YoungDiagram) (j : ℕ) :
    (top μ).rowLen j = μ.rowLen j + if j = 0 then 1 else 0 := rowLen_addCell _ _ _ _

lemma top_mem_Up (μ : YoungDiagram) : top μ ∈ Up μ :=
  mem_Up.2 ⟨le_addCell _ _ _, card_addCell _ _ _⟩

lemma top_injective : Function.Injective top := by
  intro a b h
  apply ext_rowLen
  intro i
  have := congrArg (fun m : YoungDiagram => m.rowLen i) h
  simp only [rowLen_top] at this
  omega

lemma height_top {μ : YoungDiagram} : height (top μ) ≤ max (height μ) 1 := by
  unfold height
  by_contra hc
  set c := (top μ).colLen 0
  have h1 := (rowLen_pos_iff (top μ) (c - 1)).2 (by omega)
  rw [rowLen_top, rowLen_eq_zero μ (show μ.colLen 0 ≤ c - 1 by omega)] at h1
  have : c - 1 ≠ 0 := by omega
  simp [this] at h1

lemma rowLen_zero_of_mem_Up' {lam mu : YoungDiagram} (h : mu ∈ Up lam) :
    mu.rowLen 0 = lam.rowLen 0 + if mu = top lam then 1 else 0 := by
  obtain ⟨h1, h2⟩ := mem_Up.1 h
  obtain ⟨i, hi, rfl⟩ := up_cases h1 h2
  rw [rowLen_addCell]
  by_cases e : i = 0
  · subst e
    have : addCell lam 0 hi = top lam := rfl
    simp [this]
  · have : addCell lam i hi ≠ top lam := by
      intro he
      have := congrArg (fun m : YoungDiagram => m.rowLen 0) he
      simp only [rowLen_addCell, rowLen_top] at this
      simp [Ne.symm e] at this
    simp [this, Ne.symm e]

lemma up_sum_rowLen (r : ℕ) (lam : YoungDiagram) :
    ∑ mu ∈ Up lam, schurCount mu r * mu.rowLen 0 =
      lam.rowLen 0 * (r * schurCount lam r) + schurCount (top lam) r := by
  rw [← pieri, Finset.mul_sum]
  have : ∀ mu ∈ Up lam, schurCount mu r * mu.rowLen 0 =
      lam.rowLen 0 * schurCount mu r + if mu = top lam then schurCount mu r else 0 := by
    intro mu hmu
    rw [rowLen_zero_of_mem_Up' hmu]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (top_mem_Up lam)]

/-- growth identity for the first-row moment. -/
lemma growth (r m : ℕ) :
    ∑ L ∈ partitions (m+1) r, spechtDim L * schurCount L r * L.rowLen 0 =
      r * ∑ L ∈ partitions m r, spechtDim L * schurCount L r * L.rowLen 0 +
        ∑ L ∈ partitions m r, spechtDim L * schurCount (top L) r := by
  have h1 : ∀ L ∈ partitions (m+1) r, spechtDim L * schurCount L r * L.rowLen 0 =
      ∑ K ∈ Down L, spechtDim K * (schurCount L r * L.rowLen 0) := by
    intro L hL
    rw [spechtDim_succ (mem_partitions.1 hL).1, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro K _; ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := partitions m r)
    (s' := fun K => (Up K).filter (fun L => height L ≤ r))]
  · have h2 : ∀ K ∈ partitions m r, ∑ L ∈ (Up K).filter (fun L => height L ≤ r),
        spechtDim K * (schurCount L r * L.rowLen 0) =
          r * (spechtDim K * schurCount K r * K.rowLen 0) + spechtDim K * schurCount (top K) r := by
      intro K _
      rw [Finset.sum_filter_of_ne, ← Finset.mul_sum, up_sum_rowLen]
      · ring
      · intro L _ hne
        exact height_le_of_schurCount_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.mul_sum]
  · intro L K
    rw [mem_partitions, mem_Down, Finset.mem_filter, mem_Up, mem_partitions]
    constructor
    · rintro ⟨⟨hc, hh⟩, hle, hcard⟩
      refine ⟨⟨⟨hle, by omega⟩, hh⟩, by omega, ?_⟩
      have := colLen_le_of_le hle
      unfold height at *; omega
    · rintro ⟨⟨⟨hle, hcard⟩, hh⟩, hc, _⟩
      exact ⟨⟨by omega, hh⟩, hle, by omega⟩

lemma top_sum_le (r m : ℕ) (hr : 1 ≤ r) :
    ∑ L ∈ partitions m r, spechtDim (top L) * schurCount (top L) r ≤ r ^ (m+1) := by
  rw [← main_nat r (m+1)]
  rw [← Finset.sum_image (f := fun L => spechtDim L * schurCount L r)
    (fun a _ b _ h => top_injective h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro mu hmu
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hmu
    obtain ⟨h1, h2⟩ := mem_partitions.1 hL
    rw [mem_partitions]
    refine ⟨by rw [top, card_addCell, h1], ?_⟩
    have := @height_top L
    omega
  · intros; exact Nat.zero_le _



lemma hook_eq_cellHook (μ : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    hook μ c = QAlgorithms.Papers.Independent.Dependency50.P31.cellHook μ.cells c := by
  unfold hook QAlgorithms.Papers.Independent.Dependency50.P31.cellHook
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  · have : μ.cells.filter (fun x => x.1 = c.1 ∧ c.2 ≤ x.2) =
        insert c (μ.cells.filter (fun x => x.1 = c.1 ∧ c.2 < x.2)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h1, h2⟩
        rcases h2.lt_or_eq with h | h
        · exact Or.inr ⟨hx, h1, h⟩
        · left; exact Prod.ext h1 h.symm
      · rintro (rfl | ⟨hx, h1, h2⟩)
        · exact ⟨hc, rfl, le_rfl⟩
        · exact ⟨hx, h1, h2.le⟩
    rw [this, Finset.card_insert_of_notMem]
    · have e1 : (μ.cells.filter (fun x => x.1 = c.1 ∧ c.2 < x.2)).card =
          (μ.cells.filter (fun a => a.1 = c.1 ∧ c.2 < a.2)).card := by congr 1
      have e2 : (μ.cells.filter (fun x => x.2 = c.2 ∧ c.1 < x.1)).card =
          (μ.cells.filter (fun a => a.2 = c.2 ∧ c.1 < a.1)).card := by congr 1
      omega
    · simp
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega

lemma hook_pos (μ : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ μ.cells) : 0 < hook μ c := by
  rw [hook_eq_cellHook μ hc]
  unfold QAlgorithms.Papers.Independent.Dependency50.P31.cellHook
  omega

lemma tab_bij (μ : YoungDiagram) (t : Fin μ.card → Cell μ)
    (ht : Function.Injective (fun i => (t i).val)) : Function.Bijective t := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, card_cell]
  exact ⟨fun a b h => ht (congrArg Subtype.val h), rfl⟩

lemma tableauCount_eq (μ : YoungDiagram) :
    QAlgorithms.Papers.Independent.Next46.P26.tableauCount μ = spechtDim μ := by
  unfold QAlgorithms.Papers.Independent.Next46.P26.tableauCount
  rw [spechtDim_eq]
  apply Fintype.card_congr
  exact {
    toFun := fun t => ⟨(Equiv.ofBijective t.1 (tab_bij μ t.1 t.2.1)).symm, by
      set e := Equiv.ofBijective t.1 (tab_bij μ t.1 t.2.1)
      have he : ∀ a, t.1 (e.symm a) = a := fun a => e.apply_symm_apply a
      refine ⟨e.symm.bijective, ?_, ?_⟩
      · intro a b h1 h2
        apply t.2.2.2.1
        · beta_reduce; rw [he, he]; exact h1
        · beta_reduce; rw [he, he]; exact h2
      · intro a b h1 h2
        apply t.2.2.2.2
        · beta_reduce; rw [he, he]; exact h1
        · beta_reduce; rw [he, he]; exact h2⟩
    invFun := fun T => ⟨(Equiv.ofBijective T.1 T.2.1).symm, by
      set e := Equiv.ofBijective T.1 T.2.1
      have he : ∀ i, T.1 (e.symm i) = i := fun i => e.apply_symm_apply i
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Subtype.val_injective.comp e.symm.injective
      · ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e.symm i).2
        · intro hz
          refine ⟨T.1 ⟨z, hz⟩, ?_⟩
          have : e.symm (T.1 ⟨z, hz⟩) = ⟨z, hz⟩ := e.symm_apply_apply ⟨z, hz⟩
          rw [this]
      · intro i j h1 h2
        have := T.2.2.1 (e.symm i) (e.symm j) h1 h2
        rwa [he, he] at this
      · intro i j h1 h2
        have := T.2.2.2 (e.symm i) (e.symm j) h1 h2
        rwa [he, he] at this⟩
    left_inv := fun t => by
      apply Subtype.ext
      funext i
      simp only
      rw [Equiv.symm_apply_eq]
      simp
    right_inv := fun T => by
      apply Subtype.ext
      funext c
      simp only
      rw [Equiv.symm_apply_eq]
      simp }

/-- hook length formula in our notation. -/
lemma hlf (μ : YoungDiagram) :
    (spechtDim μ : ℝ) * ∏ c ∈ μ.cells, (hook μ c : ℝ) = (μ.card.factorial : ℝ) := by
  have h := QAlgorithms.Papers.Independent.Next46.P26.hookLengthFormula μ
  rw [tableauCount_eq] at h
  have hp : QAlgorithms.Papers.Independent.Next46.P26.hookProduct μ =
      ∏ c ∈ μ.cells, (hook μ c : ℚ) := by
    unfold QAlgorithms.Papers.Independent.Next46.P26.hookProduct
    apply Finset.prod_congr rfl
    intro c hc
    rw [hook_eq_cellHook μ hc]
  rw [hp] at h
  have hne : (∏ c ∈ μ.cells, (hook μ c : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro c hc
    exact_mod_cast (hook_pos μ hc).ne'
  have hq : (spechtDim μ : ℚ) * ∏ c ∈ μ.cells, (hook μ c : ℚ) = (μ.card.factorial : ℚ) := by
    rw [h]; field_simp
  have hn : spechtDim μ * ∏ c ∈ μ.cells, hook μ c = μ.card.factorial := by exact_mod_cast hq
  exact_mod_cast hn

lemma hcf (μ : YoungDiagram) (r : ℕ) (hμ : height μ ≤ r) :
    (schurCount μ r : ℝ) * ∏ c ∈ μ.cells, (hook μ c : ℝ) =
      ∏ c ∈ μ.cells, ((r : ℝ) + (content c : ℝ)) := by
  rw [hook_content_formula r μ hμ, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c hc
  have : (hook μ c : ℝ) ≠ 0 := by exact_mod_cast (hook_pos μ hc).ne'
  field_simp

lemma top_cells (μ : YoungDiagram) : (top μ).cells = insert (0, μ.rowLen 0) μ.cells := rfl

lemma le_top (μ : YoungDiagram) : μ ≤ top μ := le_addCell _ _ _

/-- the ratio identity `(m+1) f^λ s_{λ+e₁} = f^{λ+e₁} s_λ (r + λ₁)`. -/
lemma ratio_identity (μ : YoungDiagram) (r : ℕ) (hr : 1 ≤ r) :
    ((μ.card : ℝ) + 1) * spechtDim μ * schurCount (top μ) r =
      spechtDim (top μ) * schurCount μ r * ((r : ℝ) + μ.rowLen 0) := by
  by_cases hμ : height μ ≤ r
  · have hτ : height (top μ) ≤ r := by have := @height_top μ; omega
    have A := hlf μ
    have B := hlf (top μ)
    have C := hcf μ r hμ
    have D := hcf (top μ) r hτ
    have hn : (0, μ.rowLen 0) ∉ μ.cells := notMem_addCell_cell μ 0
    rw [top_cells, Finset.prod_insert hn] at B
    rw [top_cells, Finset.prod_insert hn, Finset.prod_insert hn] at D
    rw [show (top μ).card = μ.card + 1 from card_addCell _ _ _] at B
    have hcont : (content (0, μ.rowLen 0) : ℝ) = μ.rowLen 0 := by simp [content]
    rw [hcont] at D
    set Hμ := ∏ c ∈ μ.cells, (hook μ c : ℝ)
    set Hτ := ∏ c ∈ μ.cells, (hook (top μ) c : ℝ)
    set h0 := (hook (top μ) (0, μ.rowLen 0) : ℝ)
    have hHμ : Hμ ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro c hc; exact_mod_cast (hook_pos μ hc).ne'
    have hHτ : h0 * Hτ ≠ 0 := by
      have : ∏ c ∈ (top μ).cells, (hook (top μ) c : ℝ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro c hc; exact_mod_cast (hook_pos (top μ) hc).ne'
      rwa [top_cells, Finset.prod_insert hn] at this
    apply mul_right_cancel₀ (mul_ne_zero hHμ hHτ)
    rw [Nat.factorial_succ] at B
    push_cast at B
    calc ((μ.card : ℝ) + 1) * spechtDim μ * schurCount (top μ) r * (Hμ * (h0 * Hτ))
        = ((μ.card : ℝ) + 1) * (spechtDim μ * Hμ) * (schurCount (top μ) r * (h0 * Hτ)) := by ring
      _ = ((μ.card : ℝ) + 1) * (μ.card.factorial : ℝ) *
            (((r : ℝ) + μ.rowLen 0) * ∏ c ∈ μ.cells, ((r : ℝ) + (content c : ℝ))) := by rw [A, D]
      _ = (spechtDim (top μ) * (h0 * Hτ)) * (schurCount μ r * Hμ) * ((r : ℝ) + μ.rowLen 0) := by
            rw [B, C]; ring
      _ = _ := by ring
  · have h1 : schurCount μ r = 0 := schurCount_eq_zero_of_height (by omega)
    have h2 : schurCount (top μ) r = 0 := by
      apply schurCount_eq_zero_of_height
      have := colLen_le_of_le (le_top μ)
      unfold height at *; omega
    rw [h1, h2]; simp



lemma step_t (R e t m q s : ℝ) (hR : 1 ≤ R) (hm : 0 ≤ m) (hs : s ^ 2 = m + 1)
    (hs0 : 0 < s) (hqs : q ≤ s) (ht0 : 0 ≤ t)
    (he : e ≤ m / R + 2 * q) (ht : t ^ 2 * ((m + 1) * R) ≤ R + e) : t ≤ 1 / R + 1 / s := by
  have hR0 : 0 < R := by linarith
  set u := 1 / R with hu
  set v := 1 / s with hv
  have huR : u * R = 1 := by rw [hu]; field_simp
  have hvs : v * s = 1 := by rw [hv]; field_simp
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hmu : m / R = m * u := by rw [hu]; ring
  have h1 : (u + v) ^ 2 * (s ^ 2 * R) = u * s ^ 2 + 2 * s + R := by
    have : (u + v) ^ 2 * (s ^ 2 * R) = (u * R) * u * s ^ 2 + 2 * (u * R) * (v * s) * s +
        (v * s) ^ 2 * R := by ring
    rw [this, huR, hvs]; ring
  have h2 : t ^ 2 * (s ^ 2 * R) ≤ (u + v) ^ 2 * (s ^ 2 * R) := by
    rw [h1, hs]
    rw [hmu] at he
    have : m * u ≤ (m + 1) * u := by nlinarith
    rw [hs] at h1
    nlinarith
  have h3 : t ^ 2 ≤ (u + v) ^ 2 := le_of_mul_le_mul_right h2 (by positivity)
  nlinarith [sq_nonneg (t - (u + v)), sq_nonneg (t + (u + v))]

lemma step_e (R e t m q s : ℝ) (hR : 1 ≤ R) (hm : 0 ≤ m) (hq : q ^ 2 = m) (hs : s ^ 2 = m + 1)
    (hq0 : 0 ≤ q) (hs0 : 0 < s) (he : e ≤ m / R + 2 * q) (ht : t ≤ 1 / R + 1 / s) :
    e + t ≤ (m + 1) / R + 2 * s := by
  have hqs : q * s ≤ m + 1 / 2 := by
    have h1 : (q * s) ^ 2 = m * (m + 1) := by rw [mul_pow, hq, hs]
    nlinarith [sq_nonneg (q * s - (m + 1 / 2)), mul_nonneg hq0 hs0.le]
  have h2 : 2 * q + 1 / s ≤ 2 * s := by
    rw [← sub_nonneg]
    have : 2 * s - (2 * q + 1 / s) = (2 * s ^ 2 - 2 * (q * s) - 1) / s := by
      field_simp; ring
    rw [this]
    apply div_nonneg _ hs0.le
    rw [hs]; linarith
  have h3 : (m + 1) / R = m / R + 1 / R := by ring
  linarith

/-- first-row moment, unnormalized. -/
def Emom (r m : ℕ) : ℝ := ∑ L ∈ partitions m r, (spechtDim L : ℝ) * schurCount L r * L.rowLen 0

def Tmom (r m : ℕ) : ℝ := ∑ L ∈ partitions m r, (spechtDim L : ℝ) * schurCount (top L) r

lemma Emom_succ (r m : ℕ) : Emom r (m+1) = r * Emom r m + Tmom r m := by
  have := congrArg (Nat.cast : ℕ → ℝ) (growth r m)
  push_cast at this
  exact this

lemma norm_real (r m : ℕ) : ∑ L ∈ partitions m r, (spechtDim L : ℝ) * schurCount L r = (r : ℝ) ^ m := by
  have := congrArg (Nat.cast : ℕ → ℝ) (main_nat r m)
  push_cast at this
  exact this

lemma Emom_nonneg (r m : ℕ) : 0 ≤ Emom r m := by
  unfold Emom; positivity

lemma Tmom_nonneg (r m : ℕ) : 0 ≤ Tmom r m := by
  unfold Tmom; positivity

lemma Tmom_sq (r m : ℕ) (hr : 1 ≤ r) :
    Tmom r m ^ 2 * ((m : ℝ) + 1) ≤ ((r : ℝ) ^ (m+1) + Emom r m) * (r : ℝ) ^ (m+1) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (partitions m r)
    (r := fun L => (spechtDim L : ℝ) * schurCount (top L) r)
    (f := fun L => (spechtDim L : ℝ) * schurCount L r * ((r : ℝ) + L.rowLen 0) / ((m : ℝ) + 1))
    (g := fun L => (spechtDim (top L) : ℝ) * schurCount (top L) r)
    (fun L _ => by positivity) (fun L _ => by positivity) (by
      intro L hL
      apply le_of_eq
      have R := ratio_identity L r hr
      rw [(mem_partitions.1 hL).1] at R
      field_simp
      linear_combination ((spechtDim L : ℝ) * schurCount (top L) r) * R)
  have hsumf : ∑ L ∈ partitions m r,
      (spechtDim L : ℝ) * schurCount L r * ((r : ℝ) + L.rowLen 0) / ((m : ℝ) + 1) =
        ((r : ℝ) ^ (m+1) + Emom r m) / ((m : ℝ) + 1) := by
    rw [← Finset.sum_div]
    congr 1
    have : ∀ L ∈ partitions m r, (spechtDim L : ℝ) * schurCount L r * ((r : ℝ) + L.rowLen 0) =
        r * ((spechtDim L : ℝ) * schurCount L r) +
          (spechtDim L : ℝ) * schurCount L r * L.rowLen 0 := by intros; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, norm_real, Emom,
      pow_succ]
    ring
  have hsumg : ∑ L ∈ partitions m r, (spechtDim (top L) : ℝ) * schurCount (top L) r ≤
      (r : ℝ) ^ (m+1) := by
    have := top_sum_le r m hr
    exact_mod_cast this
  rw [hsumf] at hcs
  change Tmom r m ^ 2 ≤ _ at hcs
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hA : 0 ≤ ((r : ℝ) ^ (m+1) + Emom r m) / ((m : ℝ) + 1) := by
    have := Emom_nonneg r m; positivity
  have h1 := le_trans hcs (mul_le_mul_of_nonneg_left hsumg hA)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm1] at h1
  exact h1

lemma main_bound (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    Emom r n / (r : ℝ) ^ n ≤ (n : ℝ) / r + 2 * Real.sqrt n := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < r := by linarith
  induction n with
  | zero =>
    simp only [pow_zero, div_one, Nat.cast_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero]
    unfold Emom
    rw [partitions_zero, Finset.sum_singleton]
    have : (⊥ : YoungDiagram).rowLen 0 = 0 := rowLen_eq_zero _ (by rw [colLen_bot])
    simp [this]
  | succ m ih =>
    set e := Emom r m / (r : ℝ) ^ m with he_def
    set t := Tmom r m / (r : ℝ) ^ (m+1) with ht_def
    have hpos : (0 : ℝ) < (r : ℝ) ^ m := by positivity
    have hpos1 : (0 : ℝ) < (r : ℝ) ^ (m+1) := by positivity
    have hsplit : Emom r (m+1) / (r : ℝ) ^ (m+1) = e + t := by
      rw [Emom_succ, he_def, ht_def, pow_succ]
      field_simp
    have ht0 : 0 ≤ t := div_nonneg (Tmom_nonneg r m) hpos1.le
    have hEm : Emom r m = e * (r : ℝ) ^ m := by rw [he_def]; field_simp
    have hTm : Tmom r m = t * (r : ℝ) ^ (m+1) := by rw [ht_def]; field_simp
    have hsq := Tmom_sq r m hr
    rw [hEm, hTm] at hsq
    have hsq' : t ^ 2 * (((m : ℝ) + 1) * r) ≤ r + e := by
      have hrm : (r : ℝ) ^ (m+1) = r * (r : ℝ) ^ m := by rw [pow_succ]; ring
      rw [hrm] at hsq
      have hP : (0 : ℝ) < (r : ℝ) * (r : ℝ) ^ m := by positivity
      have : (t ^ 2 * (((m : ℝ) + 1) * r)) * ((r : ℝ) * (r : ℝ) ^ m) ^ 2 ≤
          (r + e) * ((r : ℝ) * (r : ℝ) ^ m) ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_right hsq hR0.le
        have e1 : (t * (r * (r : ℝ) ^ m)) ^ 2 * ((m : ℝ) + 1) * r =
            (t ^ 2 * (((m : ℝ) + 1) * r)) * ((r : ℝ) * (r : ℝ) ^ m) ^ 2 := by ring
        have e2 : ((r : ℝ) * (r : ℝ) ^ m + e * (r : ℝ) ^ m) * ((r : ℝ) * (r : ℝ) ^ m) * r =
            (r + e) * ((r : ℝ) * (r : ℝ) ^ m) ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have hq := Real.sq_sqrt hm0
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
    have hs0 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hqs : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have htb := step_t r e t m (Real.sqrt m) (Real.sqrt ((m : ℝ) + 1)) hR hm0 hs hs0 hqs ht0 ih
      hsq'
    have := step_e r e t m (Real.sqrt m) (Real.sqrt ((m : ℝ) + 1)) hR hm0 hq hs
      (Real.sqrt_nonneg _) hs0 ih htb
    rw [hsplit]
    push_cast
    exact this

lemma wss_first_row_aux (n r : ℕ) (hr : 1 ≤ r) :
    wssExpectation n r (fun L => L.rowLen 0) ≤ (n : ℝ) / r + 2 * Real.sqrt n := by
  have : wssExpectation n r (fun L => L.rowLen 0) = Emom r n / (r : ℝ) ^ n := by
    unfold wssExpectation Emom
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intros; ring
  rw [this]
  exact main_bound r hr n

end WSN
end MixedCloning.Optimal

theorem solution (n r : ℕ) (hr : 1 ≤ r) :
    MixedCloning.Optimal.wssExpectation n r (fun L => L.rowLen 0) ≤
      (n : ℝ) / r + 2 * Real.sqrt n :=
  MixedCloning.Optimal.WSN.wss_first_row_aux n r hr
