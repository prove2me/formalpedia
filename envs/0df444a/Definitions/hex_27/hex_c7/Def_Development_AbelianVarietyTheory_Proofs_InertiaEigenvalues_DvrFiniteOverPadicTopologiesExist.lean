-- Prove2me | Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrFiniteOverPadicTopologiesExist
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrFiniteOverPadicTopologiesExist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:17.895715+00:00
-- url     : https://prove2.me/theorems/27c7e1f8-c2c0-57b6-bfc8-db7d91830741
-- title:
--   Dvr Finite Over Padic Topologies Exist
-- statement:
--   Definitions and structural lemmas for Dvr Finite Over Padic Topologies Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DvrFiniteOverPadicTopologiesExist.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PadicTop
open IsLocalRing Topology
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop TopEx)
section FracTopology
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
def fracB (ϖ : O') (i : ℕ) : Submodule O' (FractionRing O') :=
  Submodule.span O' {algebraMap O' (FractionRing O') (ϖ ^ i)}
end FracTopology
end GlobalTheory.PadicTop


