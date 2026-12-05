-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.relativeCurveTransferClass_degree
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:18.969488+00:00
-- url     : https://prove2.me/submissions/6256fcb3-0482-47c3-a66c-5748c70528cb

import Mathlib
import Definitions.hex_4b.hex_78.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveCoordinateChangeHeavy
import Definitions.hex_67.hex_7b.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClassHeavy
import Theorems.hex_ab.hex_a6.Thm_WeilConjectures_PoincareDuality_TraceFK_projectiveFibreDegree_class

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.relativeCurveTransferClass_degree`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

section

variable {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (ρ : A →+* Ω) (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m]
  {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hmΩ : (m : Ω) ≠ 0)

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ (P1 Ω)) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

set_option backward.isDefEq.respectTransparency.types false in

/-- The degree of the transferred class is the value of the curve trace -/
theorem _root_.solution
    [IsIntegral (P1 Ω)] [IsProper (P1.π Ω)] [SmoothOfRelativeDimension 1 (P1.π Ω)]
    (z : ((shriek j).obj (constZN U m)).H 2) :
    projectiveLineFibreDegree ρ v m hζ hu hmΩ
        (relativeCurveTransferClass v m j p z) =
      chartCurveTraceValue j p (P1.π Ω) m hmΩ (isPrimitiveRoot_map m hζ hu ρ) z := by
  let B := ZN.{0} m
  let F := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const (P1 Ω) B))
  let a := (shriek j).map (constIso (j ≫ p) B).inv
  let t := Sheaf.H.map ((supportedTrace j p).app (const (P1 Ω) B)) 2
    ((HFiniteEquiv p F 2).symm (Sheaf.H.map a 2 z))
  change projectiveLineFibreDegree ρ v m hζ hu hmΩ (projectiveFibreClass v m t) =
    H2muEquivZMod (P1.π Ω) m hmΩ
      (Sheaf.H.map (phi (P1.π Ω) m (isPrimitiveRoot_map m hζ hu ρ)) 2 t)
  exact projectiveFibreDegree_class ρ v m hζ hu hmΩ t

end

end WeilConjectures.PoincareDuality.TraceFK
end

end
