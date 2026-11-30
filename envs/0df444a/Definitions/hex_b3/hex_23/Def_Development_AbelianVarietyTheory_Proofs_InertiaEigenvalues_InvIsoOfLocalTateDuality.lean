-- Prove2me | Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDuality
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDuality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:24:29.020054+00:00
-- url     : https://prove2.me/theorems/b3230049-9946-59c9-978a-cd7202015622
-- title:
--   Inv Iso Of Local Tate Duality
-- statement:
--   Definitions and structural lemmas for Inv Iso Of Local Tate Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvIsoOfLocalTateDuality.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_b9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatInvIsoOfLocalTateDualityCyclotomicTwistStatement
import Definitions.hex_ba.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2TwistFromOpenUnionStatement
import Definitions.hex_9a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapH2SubtypeInjectiveStatement
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowPSmulMemOneFractionRingStatement
import Definitions.hex_4e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFGTopPPowInverseLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
noncomputable section
namespace GlobalTheory.InvColim
section Lat
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
end Lat
end GlobalTheory.InvColim


