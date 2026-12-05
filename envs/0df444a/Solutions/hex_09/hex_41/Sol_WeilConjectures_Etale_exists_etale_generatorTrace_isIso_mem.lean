-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_generatorTrace_isIso_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:59:46.526438+00:00
-- url     : https://prove2.me/submissions/6b100488-8321-4929-8e36-327d1d8dc5a6

import Mathlib
import Theorems.hex_81.hex_d1.Thm_WeilConjectures_Etale_exists_etale_generatorTrace_isIso

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_generatorTrace_isIso_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Every point has an étale neighbourhood on which the trace is an isomorphism -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (y : V) :
    ∃ (W : Scheme.{0}) (b : W ⟶ V) (_ : Etale b) (w : W), b w = y ∧ ∀ ν, IsIso (tr (b ≫ a) ν) := by
  let 𝒰 := V.affineCover
  obtain ⟨y', hy'⟩ := 𝒰.covers y
  let ι := 𝒰.f (𝒰.idx y)
  obtain ⟨x, hxcl, hx⟩ := (isClosed_closure (s := ({y'} : Set ↥(𝒰.X (𝒰.idx y))))).exists_closed_singleton
    ⟨y', subset_closure rfl⟩
  obtain ⟨W, b', _, w, hw, hiso⟩ := exists_etale_generatorTrace_isIso ℓ hℓ d hd j p hp tr htrans hchart
    (ι ≫ a) x hx
  have hopen : IsOpen (Set.range b'.base) := b'.isOpenMap.isOpen_range
  obtain ⟨z, hz⟩ : y' ∈ Set.range b'.base := by
    obtain ⟨t, ht, rfl⟩ := mem_closure_iff.mp hxcl _ hopen ⟨w, hw⟩
    exact ht
  refine ⟨W, b' ≫ ι, inferInstance, z, ?_, fun ν ↦ ?_⟩
  · change ι (b' z) = y
    rw [hz]
    exact hy'
  · have key : ∀ (e₁ e₂ : W ⟶ U) [Etale e₁] [Etale e₂], e₁ = e₂ → IsIso (tr e₁ ν) → IsIso (tr e₂ ν) := by
      rintro e₁ e₂ _ _ rfl h
      exact h
    exact key _ _ (Category.assoc b' ι a).symm (hiso ν)

end WeilConjectures.Etale
end

end
