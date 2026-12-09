-- Prove2me | solution 1 for AdvFTQC.ErrorCorrection.claim_5_19
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T22:07:36.770556+00:00
-- url     : https://prove2.me/submissions/107748b2-8d44-45ad-8f23-d38dc7e9b164

import Mathlib
import Definitions.hex_c1.hex_c7.Def_AdvFTQC_ErrorCorrection_Codes

open scoped BigOperators Matrix
open AdvFTQC.ErrorCorrection in
theorem c56_core {F : Type} [Field F] [Fintype F] [DecidableEq F] {V : Type} [Fintype V]
    [DecidableEq V] (C : CSSCode F V) (gX g'X eX e'X eZ e'Z : V → F)
    (hg : gX ∈ dual C.CX) (hg' : g'X ∈ dual C.CX)
    (he : ((((((Finset.univ.filter fun v => eX v ≠ 0) ∪ Finset.univ.filter fun v => e'X v ≠ 0) ∪
      Finset.univ.filter fun v => eZ v ≠ 0) ∪ Finset.univ.filter fun v => e'Z v ≠ 0).card : ℕ) :
        ℕ∞) < C.dist)
    (h : (gX - g'X) + (eX - e'X) ∈ C.CZ) :
    (gX - g'X) + (eX - e'X) ∈ C.CZ ⊓ dual C.CX := by
  refine Submodule.mem_inf.2 ⟨h, ?_⟩
  by_contra hx
  have hgd : gX - g'X ∈ dual C.CX := Submodule.sub_mem _ hg hg'
  have hmem : eX - e'X ∈ ((C.CZ ⊔ dual C.CX : Submodule F (V → F)) : Set (V → F)) \
      (dual C.CX : Set (V → F)) := by
    refine ⟨?_, fun hc => hx ?_⟩
    · have : eX - e'X = ((gX - g'X) + (eX - e'X)) + (-(gX - g'X)) := by abel
      rw [SetLike.mem_coe, this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right (Submodule.neg_mem _ hgd))
    · exact Submodule.add_mem _ hgd hc
  have h1 : C.distZ ≤ (hammingNorm (eX - e'X) : ℕ∞) := iInf₂_le _ hmem
  have h2 : hammingNorm (eX - e'X) ≤ ((((Finset.univ.filter fun v => eX v ≠ 0) ∪
      Finset.univ.filter fun v => e'X v ≠ 0) ∪ Finset.univ.filter fun v => eZ v ≠ 0) ∪
      Finset.univ.filter fun v => e'Z v ≠ 0).card := by
    unfold hammingNorm
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hn
    push Not at hn
    exact hv (by rw [hn.1.1.1, hn.1.1.2, sub_zero])
  have h3 : C.dist ≤ C.distZ := min_le_right _ _
  have : (hammingNorm (eX - e'X) : ℕ∞) < hammingNorm (eX - e'X) :=
    lt_of_le_of_lt (by exact_mod_cast h2) (lt_of_lt_of_le he (h3.trans h1))
  exact lt_irrefl _ this

open AdvFTQC.ErrorCorrection in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {V : Type} [Fintype V]
    [DecidableEq V] (C : CSSCode F V) (D : ℕ) (hD : (D : ℕ∞) ≤ C.dist)
    (gX g'X eX e'X eZ e'Z : V → F)
    (hg : gX ∈ dual C.CX) (hg' : g'X ∈ dual C.CX)
    (he : ((((((Finset.univ.filter fun v => eX v ≠ 0) ∪ Finset.univ.filter fun v => e'X v ≠ 0) ∪
      Finset.univ.filter fun v => eZ v ≠ 0) ∪ Finset.univ.filter fun v => e'Z v ≠ 0).card : ℕ) :
        ℝ) < (D : ℝ) / 2)
    (h : (gX - g'X) + (eX - e'X) ∈ C.CZ) :
    (gX - g'X) + (eX - e'X) ∈ C.CZ ⊓ dual C.CX := by
  refine c56_core C gX g'X eX e'X eZ e'Z hg hg' (lt_of_lt_of_le ?_ hD) h
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hlt : ((((((Finset.univ.filter fun v => eX v ≠ 0) ∪ Finset.univ.filter fun v => e'X v ≠ 0) ∪
      Finset.univ.filter fun v => eZ v ≠ 0) ∪ Finset.univ.filter fun v => e'Z v ≠ 0).card : ℕ) :
        ℝ) < D := by linarith
  exact_mod_cast hlt
