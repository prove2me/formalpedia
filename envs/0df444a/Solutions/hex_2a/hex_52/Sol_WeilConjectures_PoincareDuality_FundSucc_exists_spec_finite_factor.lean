-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_spec_finite_factor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:26.75794+00:00
-- url     : https://prove2.me/submissions/2ca3e957-7790-4642-be0b-bc0c1ce481ba

import Mathlib
import Definitions.hex_7f.hex_ed.Def_WeilConjectures_PoincareDuality_FundSuccElemFib
import Theorems.hex_6b.hex_02.Thm_WeilConjectures_PoincareDuality_FundSucc_isFinite_fromNormalization_prime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_spec_finite_factor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

/-- Zariski's main theorem for étale maps to an affine scheme -/
theorem _root_.solution (k : Type) [Field k] {B : Type} [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] {T : Scheme.{0}} [IsReduced T] (τ : T ⟶ Spec (.of B)) [Etale τ]
    [IsSeparated τ] [QuasiCompact τ] :
    ∃ (C : Type) (_ : CommRing C) (ψ : B →+* C) (_ : ψ.Finite) (ι : T ⟶ Spec (.of C)),
      IsOpenImmersion ι ∧ ι ≫ Spec.map (CommRingCat.ofHom ψ) = τ := by
  have hfin : IsFinite τ.fromNormalization := WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime k B (𝟙 _) τ
  have : IsAffine τ.normalization := isAffine_of_isAffineHom τ.fromNormalization
  let e := τ.normalization.isoSpec
  let g : Spec Γ(τ.normalization, ⊤) ⟶ Spec (.of B) := e.inv ≫ τ.fromNormalization
  let ψ : B →+* Γ(τ.normalization, ⊤) := (Spec.preimage g).hom
  have hψ : Spec.map (CommRingCat.ofHom ψ) = g := by
    simp only [ψ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hgf : IsFinite g := inferInstance
  refine ⟨Γ(τ.normalization, ⊤), inferInstance, ψ, ?_, τ.toNormalization ≫ e.hom, inferInstance,
    ?_⟩
  · rw [← hψ, IsFinite.SpecMap_iff] at hgf
    exact hgf
  · rw [hψ, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.toNormalization_fromNormalization]

end WeilConjectures.PoincareDuality.FundSucc
end

end
