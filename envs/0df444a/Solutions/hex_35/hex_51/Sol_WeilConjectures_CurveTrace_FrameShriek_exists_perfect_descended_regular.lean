-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:18.732639+00:00
-- url     : https://prove2.me/submissions/56f746ed-6ffe-47af-9d48-1fd0e03a9602

import Mathlib
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_9a.hex_51.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy1
import Definitions.hex_49.hex_33.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameConditionsHeavy2
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_62.hex_07.Thm_WeilConjectures_CurveTrace_ActionCurveModel_exists_homotopy_model

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

include hn in
/-- The descended regular complex is perfect over the group ring -/
theorem _root_.solution :
    ∃ (P : CochainComplex (ModuleCat.{1} (FrameFibreModule.algebra R n)) ℤ),
      Nonempty (HomotopyEquiv P (descendedRegularComplex c U R n)) ∧
        (∀ i, Finite (P.X i)) ∧
          (∀ i, Module.Projective (FrameFibreModule.algebra R n) (P.X i)) ∧
            (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by
  let F := coefficients U R n
  let π := pullback.fst c (toBase k)
  let A : Action (SmallEtaleAbelianSheaf (geom c)) (FrameCover.Group M) :=
    ⟨descendedCoefficient c F, descendedCoefficientAction c F (action U R n)⟩
  have hc : IsConstructibleTorsion A.V :=
    isConstructibleTorsion_pullback π (constructible_over_field U R n c)
  have hi (x : geom c) : Injective (TorsionActions.throughModule
      (sf (Godement.point (geom c) x)) n A.V
      (descendedCoefficientKilled c F n (killed U R n)) A.ρ) :=
    injective_pullback_fibre U R n π (geomPt (geom c) x)
  have hn' : (n : AlgebraicClosure k) ≠ 0 := by
    intro h
    apply hn
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [map_natCast, map_zero]
    exact h
  exact ActionCurveModel.exists_homotopy_model (geomToSpec c) A n
    (descendedCoefficientKilled c F n (killed U R n)) hi hc hn'

variable (p : ℕ) [Fact p.Prime] [CharP k p]

end WeilConjectures.CurveTrace.FrameShriek
end

end
