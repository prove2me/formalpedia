-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TrC2.pushAdj_counit_eq_trace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:07.888946+00:00
-- url     : https://prove2.me/submissions/076dfc79-6a5d-48b9-9192-f9d7437c5b13

import Mathlib
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush
import Definitions.hex_21.hex_d6.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TrC2.pushAdj_counit_eq_trace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- For a finite étale map, the counit of $\pi_!\dashv\pi^*$ is the trace -/
theorem _root_.solution {U U' : Scheme.{0}} (π : U' ⟶ U) [AlgebraicGeometry.Etale π]
    [IsFinite π] (G : SmallEtaleAbelianSheaf U) :
    (pushAdj π (ShriekFin.shriekIsoPushforward π)).counit.app G = TraceFormula.Finiteness.trace π G := by
  have key : ShriekFin.theta π =
      ((shriekAdj π).leftAdjointUniq (ShriekFin.pushforwardRestrAdj π)).hom := by
    apply NatTrans.ext
    funext F
    apply ((shriekAdj π).homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact ((shriekAdj π).homEquiv _ _).apply_symm_apply ((ShriekFin.psi π).app F)
  have h1 := Adjunction.leftAdjointUniq_hom_app_counit (shriekAdj π)
    (ShriekFin.pushforwardRestrAdj π) G
  rw [← key] at h1
  change (ShriekFin.shriekIsoPushforward π).inv.app _ ≫ (shriekAdj π).counit.app G = _
  rw [← h1]
  change (ShriekFin.shriekIsoPushforward π).inv.app _ ≫
    ((ShriekFin.shriekIsoPushforward π).hom.app _ ≫ (ShriekFin.traceNat π).app G) = _
  rw [Iso.inv_hom_id_app_assoc]
  rfl

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end
