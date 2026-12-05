-- Prove2me | solution 1 for WeilConjectures.Etale.o4e8_locallyProjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:48:59.578709+00:00
-- url     : https://prove2.me/submissions/93f7c3a1-aace-4cf8-9ef8-0a3bf36c3fd3

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.o4e8_locallyProjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

set_option Elab.async false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Finite morphisms are locally projective -/
theorem _root_.solution (K : Type) [Field K] {M W : Scheme.{0}}
    (s : W ⟶ Spec (.of K)) [LocallyOfFiniteType s] (p : M ⟶ W) [IsFinite p] :
    LocallyProjective K p := by
  intro x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h1 : (s.appLE ⊤ V le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) s inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _
  have h2 : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective
  let φ0 : K →+* Γ(W, V) := (s.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have hφ0 : φ0.FiniteType := h1.comp h2
  let _ : Algebra K Γ(W, V) := φ0.toAlgebra
  have hA : Algebra.FiniteType K Γ(W, V) := hφ0
  have : IsNoetherianRing Γ(W, V) := Algebra.FiniteType.isNoetherianRing K Γ(W, V)
  let u : Spec (.of Γ(W, V)) ⟶ W := hV.fromSpec
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec Γ(W, V) 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  have : IsProper (pullback.fst u p ≫ 𝟙 (Spec (.of Γ(W, V)))) := by
    rw [Category.comp_id]; exact MorphismProperty.pullback_fst _ _ inferInstance
  obtain ⟨N, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of Γ(W, V)))) (pullback.fst u p) 0
    (inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec Γ(W, V) 0)) (IsIso.inv_hom_id _)
  refine ⟨Γ(W, V), inferInstance, inferInstance, hA, u, inferInstance, N, ιZ, hZ, ?_, ?_⟩
  · rw [IsAffineOpen.range_fromSpec]; exact hxV
  · rw [hZπ, Category.comp_id]

end WeilConjectures.Etale
end

end
