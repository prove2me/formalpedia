-- Prove2me | Definitions.hex_06.hex_12.Def_KCF_PT_E
-- name    : KCF_PT_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:35:49.024505+00:00
-- url     : https://prove2.me/theorems/061266da-6e7e-4413-97d0-c656939ca537
-- title:
--   Bounded loops and comparisons for probabilistic statements
-- statement:
--   Counting loops `for i < N do body` and equality/order conditionals for probabilistic statements, with expectation-triple rules driven by a loop invariant and a family of potentials.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_23.hex_a5.Def_KCF_PT_D

open Classical

namespace KColoringFaster.RAM
open CongruencyTU

def PS.forL (i : ℕ) (hi : Ex) (body : PS) : PS :=
  .seq (.st (.asg i (.c 0)))
    (.loop (.v i) (.sub hi (.c 1)) (.seq body (.st (.asg i (.add (.v i) (.c 1))))))

def PS.ifLe (a b : Ex) (s1 s2 : PS) : PS := .ite a b s1 s2

def PS.ifEq (a b : Ex) (s1 s2 : PS) : PS := .ite a b (.ite b a s1 s2) s2

namespace PSHT

variable {W : ℕ}

theorem st_inv {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f)
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) (fun σ => Q σ ∧ f σ0 ≤ f σ) T) :
    PSHT W (.st s) P Q f f 0 T := st h hf hf

theorem forL {i : ℕ} {hi : Ex} {body : PS} {P : (ℕ → ℤ) → Prop} (N : ℕ)
    (Inv : ℕ → (ℕ → ℤ) → Prop) (g : ℕ → (ℕ → ℤ) → ℝ) {Kb Tb : ℕ}
    (h16 : 16 ≤ i) (hdi : hi.depth ≤ 14) (hN : N + 2 < 2 ^ W)
    (hP : ∀ σ, P σ → Inv 0 (Function.update σ i 0))
    (hInv : ∀ j σ, j ≤ N → Inv j σ → hi.ok W σ ∧ hi.eval σ = N)
    (hupd : ∀ j σ (z : ℤ), Inv j σ → Inv j (Function.update σ i z))
    (hg : ∀ j, Inv16 (g j)) (hgupd : ∀ j σ (z : ℤ), g j (Function.update σ i z) = g j σ)
    (hbody : ∀ j, j < N → PSHT W body (fun σ => Inv j σ ∧ σ i = j)
      (fun σ => Inv (j + 1) σ ∧ σ i = j) (g (j + 1)) (g j) Kb Tb) :
    PSHT W (PS.forL i hi body) P (fun σ => Inv N σ ∧ σ i = N) (g N) (g 0) (N * Kb)
      (forCost N hi.size Tb) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hN
  have h1 : PSHT W (.st (.asg i (.c 0))) P (fun σ => Inv 0 σ ∧ σ i = 0) (g 0) (g 0) 0 (1 + 1) := by
    apply st _ (hg 0) (hg 0)
    intro σ0 hσ0
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨h16, by simp [Ex.ok], ⟨hP σ hσ0, by simp [Ex.eval]⟩, ?_⟩
    simp only [Ex.eval]; rw [hgupd]
  let LI : ℕ → (ℕ → ℤ) → Prop := fun k σ => k ≤ N ∧ Inv (N - k) σ ∧ σ i = ((N - k : ℕ) : ℤ)
  let G : ℕ → (ℕ → ℤ) → ℝ := fun k => g (N - k)
  have hl := loop (W := W) (a := .v i) (b := .sub hi (.c 1))
    (s := .seq body (.st (.asg i (.add (.v i) (.c 1))))) LI G (Kb := Kb + 0) (Tb := Tb + 4)
    (by simp [Ex.depth]) (by simp [Ex.depth]; omega)
    (fun k σ hh => by
      obtain ⟨hk, hI, _⟩ := hh
      obtain ⟨ho, he⟩ := hInv (N - k) σ (by omega) hI
      refine ⟨h16, ho, by simp [Ex.ok, hW0], ?_⟩
      simp only [Ex.eval, he]
      have : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) ∨ N = 0 := by omega
      rcases this with h | h
      · rw [h]; simp; omega
      · subst h; simp [hW0])
    (fun σ hh => by
      obtain ⟨hk, hI, hi'⟩ := hh
      obtain ⟨_, he⟩ := hInv (N - 0) σ (by omega) hI
      simp only [Ex.eval, he, hi']; push_cast; omega)
    (fun k σ hh => by
      obtain ⟨hk, hI, hi'⟩ := hh
      obtain ⟨_, he⟩ := hInv (N - (k + 1)) σ (by omega) hI
      simp only [Ex.eval, he, hi']; push_cast; omega)
    (fun k => hg (N - k))
    (fun k => by
      by_cases hk : k + 1 ≤ N
      · have hb := hbody (N - (k + 1)) (by omega)
        have hinc : PSHT W (.st (.asg i (.add (.v i) (.c 1))))
            (fun σ => Inv (N - (k + 1) + 1) σ ∧ σ i = ((N - (k + 1) : ℕ) : ℤ)) (LI k)
            (g (N - (k + 1) + 1)) (g (N - (k + 1) + 1)) 0 4 := by
          apply st _ (hg _) (hg _)
          intro σ0 hσ0
          apply SHT.asg (by simp [Ex.depth])
          rintro σ rfl
          obtain ⟨hI', hi''⟩ := hσ0
          refine ⟨h16, ⟨h16, by simp [Ex.ok, hW0], ?_⟩, ⟨by omega, ?_, ?_⟩, ?_⟩
          · simp only [Ex.eval, hi'']; push_cast
            have : ((N - (k + 1) : ℕ) : ℤ) + 1 = ((N - (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [this, Int.natAbs_natCast]; omega
          · have := hupd _ σ (Ex.eval σ ((Ex.v i).add (Ex.c 1))) hI'
            rwa [show N - (k + 1) + 1 = N - k by omega] at this
          · simp only [Function.update_self, Ex.eval, hi'']; push_cast; omega
          · rw [hgupd]
        have := seq hb hinc
        refine this.mono (fun σ ⟨_, hI, hi'⟩ => ⟨hI, hi'⟩) (fun _ h => h) (hg _) (hg _) (hg _)
          (hg _) (fun σ _ => by simp only [G, show N - (k + 1) + 1 = N - k by omega]; exact le_rfl)
          (fun σ _ => le_rfl) le_rfl (by omega)
      · intro m ⟨σ, ⟨hk', _⟩, _⟩
        omega) N
  have h2 := hl.mono (P' := fun σ => Inv 0 σ ∧ σ i = 0) (Q' := fun σ => Inv N σ ∧ σ i = N)
    (f' := g N) (g' := g 0)
    (fun σ ⟨hI, hi'⟩ => ⟨le_rfl, by simpa using hI, by simpa using hi'⟩)
    (fun σ ⟨_, hI, hi'⟩ => ⟨by simpa using hI, by simpa using hi'⟩)
    (hg _) (hg N) (hg _) (hg 0) (fun σ _ => by simp [G]) (fun σ _ => by simp [G]) le_rfl le_rfl
  refine (seq h1 h2).mono (fun _ h => h) (fun _ h => h) (hg N) (hg N) (hg 0) (hg 0)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by simp) (le_of_eq ?_)
  simp only [forCost, Ex.size]

end PSHT

end KColoringFaster.RAM


