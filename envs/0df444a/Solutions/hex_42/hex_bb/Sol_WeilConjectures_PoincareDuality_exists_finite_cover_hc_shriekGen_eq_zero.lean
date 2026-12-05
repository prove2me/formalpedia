-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_finite_cover_hc_shriekGen_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:24.949484+00:00
-- url     : https://prove2.me/submissions/fd0bc0d5-95c6-4aec-a717-7d5c0bf13c5e

import Mathlib
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_finite_cover_hc_shriekGen_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

include g in

/-- A finite étale cover on which compactly supported cohomology below the top degree dies -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0)
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ)
    [SmoothOfRelativeDimension d (jCompl i ≫ g)] (hfund : FundamentalLemma ℓ d) {V : Scheme.{0}}
    (j : V ⟶ (openCompl i).toScheme) [Etale j] [CompactSpace V] (ν : ℕ) :
    ∃ (n : ℕ) (Wk : Fin n → Scheme.{0}) (hk : ∀ k, Wk k ⟶ V) (_ : ∀ k, Etale (hk k)),
      (∀ k, IsAffine (Wk k)) ∧ ⋃ k, Set.range (hk k) = Set.univ ∧
        ∀ k q, q ≠ 2 * d → hcMap i (shriekGenMap ℓ j (hk k) ν) q = 0 := by
  classical
  have hpt : ∀ v : V, ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : Etale h), IsAffine W ∧
      v ∈ Set.range h ∧ ∀ q, q ≠ 2 * d → hcMap i (shriekGenMap ℓ j h ν) q = 0 := by
    intro v
    obtain ⟨v₀, hv₀, hcl⟩ := (isClosed_closure (s := ({v} : Set V))).exists_closed_singleton
      ⟨v, subset_closure rfl⟩
    obtain ⟨W, h, hh, hW, hmem, hz⟩ := hfund K hℓ Xb Zc g i hproj V j ν v₀ hcl
    have hopen : IsOpen (Set.range h) := h.isOpenMap.isOpen_range
    exact ⟨W, h, hh, hW, (specializes_iff_mem_closure.2 hv₀).mem_open hopen hmem, hz⟩
  choose W h hh hW hmem hz using hpt
  have hopen : ∀ v, IsOpen (Set.range (h v)) := fun v ↦ by
    have := hh v
    exact (h v).isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun v _ ↦ Set.mem_iUnion.2 ⟨v, hmem v⟩)
  let e := t.equivFin
  refine ⟨t.card, fun k ↦ W (e.symm k).1, fun k ↦ h (e.symm k).1, fun k ↦ hh _, fun k ↦ hW _, ?_,
    fun k ↦ hz _⟩
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨v, hv, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  refine Set.mem_iUnion.2 ⟨e ⟨v, hv⟩, ?_⟩
  show y ∈ Set.range (h (e.symm (e ⟨v, hv⟩)).1)
  rw [Equiv.symm_apply_apply]
  exact hy

end Steps

end WeilConjectures.PoincareDuality
end

end
