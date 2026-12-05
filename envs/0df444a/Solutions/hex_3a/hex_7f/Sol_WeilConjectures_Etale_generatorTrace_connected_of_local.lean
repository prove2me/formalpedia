-- Prove2me | solution 1 for WeilConjectures.Etale.generatorTrace_connected_of_local
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:02:30.140803+00:00
-- url     : https://prove2.me/submissions/26d5e243-fdaa-4051-a99b-4f61da7e2461

import Mathlib
import Theorems.hex_6a.hex_b9.Thm_WeilConjectures_Etale_compactH_generated_by_generatorTraces
import Theorems.hex_09.hex_41.Thm_WeilConjectures_Etale_exists_etale_generatorTrace_isIso_mem
import Theorems.hex_42.hex_7b.Thm_WeilConjectures_Etale_generatorTrace_section_eq_of_connected

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.generatorTrace_connected_of_local`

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

/-- For a connected smooth scheme, the trace on $H^{2d}_c$ is an isomorphism (local route) -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) [SmoothOfRelativeDimension d (j ≫ p)]
    (tr : ∀ {V : Scheme.{0}} (a : V ⟶ U) [Etale a] (ν : ℕ),
      (compactH j (2 * d)).obj ((shriek a).obj (const V (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν)
    (htrans : ∀ {W V : Scheme.{0}} (a : V ⟶ U) [Etale a] (b : W ⟶ V) [Etale b] (ν : ℕ),
      (compactH j (2 * d)).map (genTransition a b (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b ≫ a) ν)
    (hchart : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ),
      tr ι ν = chartBaseTrace ℓ hℓ d j p hp ι D ν)
    {V : Scheme.{0}} (a : V ⟶ U) [Etale a] [ConnectedSpace V] (ν : ℕ) : IsIso (tr a ν) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty V)
  obtain ⟨W₀, b₀, hb₀, w₀, -, hi₀⟩ := exists_etale_generatorTrace_isIso_mem ℓ hℓ d hd j p hp tr htrans hchart a y
  haveI := hi₀ ν
  let H := compactH j (2 * d)
  let s := inv (tr (b₀ ≫ a) ν) ≫ H.map (genTransition a b₀ (Lam.{0} ℓ ν))
  have hs : s ≫ tr a ν = 𝟙 _ := by
    simp only [s, Category.assoc]
    rw [show H.map (genTransition a b₀ (Lam.{0} ℓ ν)) ≫ tr a ν = tr (b₀ ≫ a) ν from htrans a b₀ ν,
      IsIso.inv_hom_id]

  have hsurj : Function.Surjective s := by
    intro z
    have hz := compactH_generated_by_generatorTraces ℓ hℓ d hd j p hp tr htrans hchart a ν z
    refine (AddSubgroup.closure_le (K := s.hom.range)).2 ?_ hz
    rintro _ ⟨W, b, hb, ⟨w₁⟩, hi, x, rfl⟩
    haveI := hi ν
    have hc := generatorTrace_section_eq_of_connected ℓ hℓ d hd j p hp tr htrans hchart a b b₀ w₁ w₀ ν
    refine ⟨tr (b ≫ a) ν x, ?_⟩
    have he : tr (b ≫ a) ν ≫ s = H.map (genTransition a b (Lam.{0} ℓ ν)) := by
      change tr (b ≫ a) ν ≫ inv (tr (b₀ ≫ a) ν) ≫ H.map (genTransition a b₀ (Lam.{0} ℓ ν)) = _
      rw [← hc, IsIso.hom_inv_id_assoc]
    change (tr (b ≫ a) ν ≫ s) x = _
    rw [he]
  haveI : Epi s := (AddCommGrpCat.epi_iff_surjective s).2 hsurj
  have hs' : tr a ν ≫ s = 𝟙 _ := by
    rw [← cancel_epi s, ← Category.assoc, hs, Category.id_comp, Category.comp_id]
  exact ⟨⟨s, hs', hs⟩⟩

end WeilConjectures.Etale
end

end
