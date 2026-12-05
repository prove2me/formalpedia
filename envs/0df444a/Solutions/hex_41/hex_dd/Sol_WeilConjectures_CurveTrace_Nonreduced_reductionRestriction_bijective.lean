-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:00.42597+00:00
-- url     : https://prove2.me/submissions/1739eb04-047b-4bde-9e54-1d880e1caca4

import Mathlib
import Theorems.hex_22.hex_de.Thm_WeilConjectures_PoincareDuality_TraceFK_universalHomeo_pullbackCoeff_bijective
import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.reductionRestriction_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.CurveTrace.Nonreduced

open WeilConjectures.PoincareDuality.TraceFK (universalHomeo_pullbackCoeff_bijective)

private theorem reduction_pullback_bijective (P : Scheme.{0})
    (F : SmallEtaleAbelianSheaf P) (q : ℕ) :
    Function.Bijective (pullbackCoeff (reductionInclusion P)
      ((smallEtalePullbackPushforwardAdjunction (reductionInclusion P)).unit.app F) q) := by
  have : Surjective (reductionInclusion P) := by
    refine ⟨fun x => ?_⟩
    change x ∈ Set.range P.nilradical.subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    trivial
  exact universalHomeo_pullbackCoeff_bijective (reductionInclusion P) F q

/-- Restriction to the reduction is bijective on $H^2_c(X,\mu_n)$ -/
theorem _root_.solution
    {k : Type} [hk : Field k] [hAlg : IsAlgClosed k] {X P : Scheme.{0}}
    (j : X ⟶ P) [hOpen : IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) :
    Function.Bijective (reductionRestriction j n) := by
  let hRoots : IsIso (muRestriction (reducedSourceMap j) n) :=
    muRestriction_isIso (reducedSourceMap j) (j ≫ p) n hn
  let e := (shriekCartesianIso j (reductionInclusion P)
    (reducedSourceMap j) (reducedOpenMap j)
    (IsPullback.of_hasPullback j (reductionInclusion P))).app
      (WeilConjectures.Etale.mu X n)
  have hMiddle := ConcreteCategory.bijective_of_isIso
    ((Sheaf.functorH.{1, 1} (smallEtaleSiteTopology (reduction P)) 2).mapIso e).hom
  have hLast := ConcreteCategory.bijective_of_isIso
    ((compactH (reducedOpenMap j) 2).map (muRestriction (reducedSourceMap j) n))
  exact hLast.comp (hMiddle.comp
    (reduction_pullback_bijective P ((shriek j).obj (WeilConjectures.Etale.mu X n)) 2))

end WeilConjectures.CurveTrace.Nonreduced
end

end
