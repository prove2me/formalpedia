-- Prove2me | Definitions.hex_8c.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDim
-- name    : Development_EtaleCohomology_EtaleSheaves_CurveKrullDim
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:34.948313+00:00
-- url     : https://prove2.me/theorems/8c4e569d-34f0-568e-b5fe-3dee0215ba8f
-- title:
--   Curve Krull Dim
-- statement:
--   Definitions and structural lemmas for Curve Krull Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveKrullDim.lean

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_bb.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDimTopology
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 Set Topology TopologicalSpace
namespace LateralTheory.E.CurveKrullDim
def LeafCurveNotPoint : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω),
  IsCurve c → ¬ Subsingleton C
end LateralTheory.E.CurveKrullDim


