-- Prove2me | Definitions.hex_75.hex_07.Def_KCF_Norm_C
-- name    : KCF_Norm_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:28:03.656432+00:00
-- url     : https://prove2.me/theorems/75077f3b-da34-4687-b1de-7141813504cc
-- title:
--   Normalization program: propagation step program text
-- statement:
--   Program text of one propagation step of rule (ii) (fix a singleton list $L(v) = \{c\}$, delete $v$, and delete $c$ from the lists of its remaining neighbours) and basic facts about the deletion-flag addresses and the current lists read through the flags.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_2d.hex_67.Def_KCF_Norm_B

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

/-! ## Phase 1 program -/

def DELK : St := St.seqs [
  .wr (.add (.v 32) kIdx) (.c 1),
  .wr (.add (.v 31) (.v 22)) (.sub (eCNT (.v 22)) (.c 1)),
  .ite (eCNT (.v 22)) (.c 0) (.asg 25 (.c 1)) .skip]

def KBODY : St := .ite (eDEL kIdx) (.c 0) (St.ifEq (eIN kIdx) (.v 26) DELK .skip) .skip

def UPROC : St := St.seqs [.asg 33 (eOFF (.v 22)), .asg 34 (eIN (.v 33)), St.forL 23 (.v 34) KBODY]

/-- adjacency bit `A[v][u]` at input position `1 + v*n + u` -/
def eADJ : Ex := eIN (.add (.add (.c 1) (.mul (.v 21) (.v 20))) (.v 22))

def UBODY : St := .ite (eDEAD (.v 22)) (.c 0) (.ite (.c 1) eADJ UPROC .skip) .skip

def FBODY : St := .ite (eDEL kIdx) (.c 0) (.asg 26 (eIN kIdx)) .skip

def STEP : St := St.seqs [
  .asg 33 (eOFF (.v 21)),
  .asg 34 (eIN (.v 33)),
  St.forL 23 (.v 34) FBODY,
  .wr (.add (.v 30) (.v 21)) (.c 1),
  St.forL 22 (.v 20) UBODY]

def VBODY : St :=
  .ite (eDEAD (.v 21)) (.c 0) (.ite (.v 25) (.c 0) (St.ifEq (eCNT (.v 21)) (.c 1) STEP .skip) .skip) .skip

def PASS : St := St.forL 21 (.v 20) VBODY

def phase1 : St := St.forL 24 (.add (.v 20) (.c 1)) PASS

/-! ## Generic facts -/

variable (I : ListInstance)

noncomputable def DA (v k : ℕ) : ℕ := EE I + I.n + I.n + I.n + (offN I v + 1 + k)

theorem colN_inj (v k1 k2 : ℕ) (h1 : k1 < szN I v) (h2 : k2 < szN I v) (h : colN I v k1 = colN I v k2) :
    k1 = k2 := by
  have hl1 : k1 < ((LN I v).sort (· ≤ ·)).length := by simpa [szN] using h1
  have hl2 : k2 < ((LN I v).sort (· ≤ ·)).length := by simpa [szN] using h2
  simp only [colN, List.getD_eq_getElem _ _ hl1, List.getD_eq_getElem _ _ hl2] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h

/-- Addresses of deletion flags of distinct entries are distinct. -/
theorem DA_inj (v w k l : ℕ) (hv : v < I.n) (hw : w < I.n) (hk : k < szN I v) (hl : l < szN I w)
    (h : DA I v k = DA I w l) : v = w ∧ k = l := by
  unfold DA at h
  rcases lt_trichotomy v w with hvw | hvw | hvw
  · have := offN_mono I (show v + 1 ≤ w by omega); rw [offN_succ] at this; omega
  · subst hvw; exact ⟨rfl, by omega⟩
  · have := offN_mono I (show w + 1 ≤ v by omega); rw [offN_succ] at this; omega

theorem DA_lt (v k : ℕ) (hv : v < I.n) (hk : k < szN I v) :
    EE I + I.n + I.n + I.n ≤ DA I v k ∧ DA I v k < EE I + I.n + I.n + I.n + LL I := by
  have := entry_lt I v k hv hk; unfold DA; omega

theorem curSet_eq (σ : ℕ → ℤ) (v : ℕ) : curSet I σ v =
    ((Finset.range (szN I v)).filter (fun k => σ (DA I v k) = 0)).image (colN I v) := rfl

theorem curSet_upd (σ : ℕ → ℤ) (v : ℕ) (a : ℕ) (z : ℤ) (h : ∀ k, k < szN I v → a ≠ DA I v k) :
    curSet I (Function.update σ a z) v = curSet I σ v := by
  rw [curSet_eq, curSet_eq]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Function.update_of_ne (h k (Finset.mem_range.mp hk)).symm]

theorem curSet_sub (σ : ℕ → ℤ) (v : ℕ) : curSet I σ v ⊆ LN I v := by
  rw [curSet_eq, ← image_colN]
  exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- Deleting one present entry. -/
theorem curSet_del (σ : ℕ → ℤ) (v k : ℕ) (hk : k < szN I v) (h0 : σ (DA I v k) = 0) (z : ℤ)
    (hz : z ≠ 0) :
    curSet I (Function.update σ (DA I v k) z) v = (curSet I σ v).erase (colN I v k) := by
  rw [curSet_eq, curSet_eq]
  have : (Finset.range (szN I v)).filter (fun k' => Function.update σ (DA I v k) z (DA I v k') = 0) =
      ((Finset.range (szN I v)).filter (fun k' => σ (DA I v k') = 0)).erase k := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    by_cases hkk : k' = k
    · subst hkk; simp [hz]
    · have hne : DA I v k' ≠ DA I v k := by unfold DA; omega
      rw [Function.update_of_ne hne]; tauto
  rw [this]
  ext c
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨hak, ha, ha0⟩, rfl⟩
    exact ⟨fun h => hak (colN_inj I v a k ha hk h), a, ⟨ha, ha0⟩, rfl⟩
  · rintro ⟨hne, a, ⟨ha, ha0⟩, rfl⟩
    exact ⟨a, ⟨fun h => hne (h ▸ rfl), ha, ha0⟩, rfl⟩

theorem colN_mem_curSet (σ : ℕ → ℤ) (v k : ℕ) (hk : k < szN I v) (h0 : σ (DA I v k) = 0) :
    colN I v k ∈ curSet I σ v := by
  rw [curSet_eq]; exact Finset.mem_image_of_mem _ (by simp [hk, h0])

theorem colN_not_mem_curSet (σ : ℕ → ℤ) (v k : ℕ) (hk : k < szN I v) (h1 : σ (DA I v k) ≠ 0) :
    colN I v k ∉ curSet I σ v := by
  rw [curSet_eq, Finset.mem_image]
  rintro ⟨k', hk', heq⟩
  rw [Finset.mem_filter, Finset.mem_range] at hk'
  have := colN_inj I v k' k hk'.1 hk heq
  subst this; exact h1 hk'.2

end KColoringFaster.ListBootstrap.Norm


