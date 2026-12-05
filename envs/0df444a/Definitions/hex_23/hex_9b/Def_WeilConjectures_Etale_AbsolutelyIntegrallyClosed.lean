-- Prove2me | Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed
-- name    : WeilConjectures_Etale_AbsolutelyIntegrallyClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:06:08.307085+00:00
-- url     : https://prove2.me/theorems/239b931b-580e-4eb5-8d17-b37a6c62a3c6
-- title:
--   Rings in which every monic polynomial has a root
-- statement:
--   A commutative ring $S$ is called **absolutely integrally closed** here if every monic polynomial of positive degree over $S$ has a root in $S$.
--
--   - The property passes to quotients (images under surjective ring maps).
--   - **Lifting roots.** Let $S$ be such a ring and $\rho\colon S\to L$ a ring map to an integral domain. For every monic $f\in S[X]$ and every root $x\in L$ of the image of $f$, there is a root $a\in S$ of $f$ with $\rho(a)=x$.
--
--   No integral domain hypothesis is made on $S$.
-- source:
--   Elementary; the notion is the one used in the proof of Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 80.6 (tag 09ZA), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
import Definitions.hex_55.hex_91.Def_WeilConjectures_Etale_HenselFEtLift
import Definitions.hex_2a.hex_cb.Def_WeilConjectures_Etale_ProEtaleLimitLocalDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rings in which every monic polynomial has a root -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

/-- Every monic polynomial of positive degree over the ring has a root in the ring. -/
def IsAIC (S : Type*) [CommRing S] : Prop :=
  ∀ f : S[X], f.Monic → 0 < f.natDegree → ∃ a, f.IsRoot a

lemma IsAIC.of_surjective {S S' : Type*} [CommRing S] [CommRing S'] (h : IsAIC S) (φ : S →+* S')
    (hφ : Function.Surjective φ) : IsAIC S' := by
  intro f hf hd
  obtain ⟨g, hg, hgd, hgm⟩ := lifts_and_natDegree_eq_and_monic
    (Polynomial.lifts_iff_coeff_lifts f |>.2 fun n ↦ hφ _) hf
  obtain ⟨a, ha⟩ := h g hgm (hgd ▸ hd)
  refine ⟨φ a, ?_⟩
  rw [← hg]
  exact ha.map

theorem IsAIC.exists_root_lift {S : Type*} [CommRing S] (h : IsAIC S) {L : Type*} [CommRing L]
    [IsDomain L] (ρ : S →+* L) :
    ∀ (n : ℕ) (f : S[X]), f.natDegree = n → f.Monic → ∀ {x : L}, f.eval₂ ρ x = 0 →
      ∃ a, f.IsRoot a ∧ ρ a = x := by
  intro n
  induction n with
  | zero =>
    intro f hn hf x hx
    have : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hn
    subst this
    simp at hx
  | succ n ih =>
    intro f hn hf x hx
    have : Nontrivial S := by
      by_contra hS
      rw [not_nontrivial_iff_subsingleton] at hS
      simp [Subsingleton.elim f 0] at hn
    obtain ⟨a, ha⟩ := h f hf (by omega)
    have hfac := (mul_divByMonic_eq_iff_isRoot.2 ha)
    set g := f /ₘ (X - C a)
    have hgm : g.Monic := (monic_X_sub_C a).of_mul_monic_left (hfac.symm ▸ hf)
    have hgn : g.natDegree = n := by
      have := (monic_X_sub_C a).natDegree_mul hgm
      rw [hfac, natDegree_X_sub_C] at this
      omega
    rw [← hfac, eval₂_mul] at hx
    rcases mul_eq_zero.1 hx with h1 | h1
    · refine ⟨a, ha, ?_⟩
      simp only [eval₂_sub, eval₂_X, eval₂_C] at h1
      exact (sub_eq_zero.1 h1).symm
    · obtain ⟨b, hb, hbx⟩ := ih g hgn hgm h1
      refine ⟨b, ?_, hbx⟩
      rw [← hfac, IsRoot, eval_mul, hb.eq_zero, mul_zero]

end WeilConjectures.Etale.B7


