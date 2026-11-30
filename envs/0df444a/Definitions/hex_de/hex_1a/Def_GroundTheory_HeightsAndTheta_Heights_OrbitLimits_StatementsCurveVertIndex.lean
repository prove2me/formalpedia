-- Prove2me | Definitions.hex_de.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndex
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T05:14:16.700096+00:00
-- url     : https://prove2.me/theorems/de1a56ec-3efd-434b-83fc-2ee22f2104bc
-- title:
--   Statements Curve Vert Index
-- statement:
--   Definitions and structural lemmas for Statements Curve Vert Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveVertIndex.lean

import Mathlib
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
def CurveVertIndex.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (s : MRing ι) (d : K → ℕ),
    IsArithVar (mCoordIdeal y) 1 → IsMultiHomog s d → s ∉ mCoordIdeal y →
      vertR (mCoordIdeal y) (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) s =
        Real.log (genIndex (chartLat y (fun k => (d k : ℤ)) 1) (curveMul y (aeval y s)))
namespace CurveVertIndex
end CurveVertIndex
end GroundTheory.Heights₂.Heights.Targets


