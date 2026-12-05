-- Prove2me | Definitions.hex_fa.hex_b6.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SumNormSqUnitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:36.220131+00:00
-- url     : https://prove2.me/theorems/fab62e63-c81a-5344-a768-04c7f59a6f1e
-- title:
--   Sum Norm Sq Unitary
-- statement:
--   Definitions and structural lemmas for Sum Norm Sq Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SumNormSqUnitary.lean

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_fe.hex_9d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CxPts
open GroundTheory.Heights₂.Heights (HermNorm ArchData)
namespace ChowFormHeightComparison₂.CF
def normOf {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (h : M.det ≠ 0) : HermNorm m :=
  ⟨M⁻¹, Matrix.isUnit_nonsing_inv_det M h.isUnit⟩
end ChowFormHeightComparison₂.CF


