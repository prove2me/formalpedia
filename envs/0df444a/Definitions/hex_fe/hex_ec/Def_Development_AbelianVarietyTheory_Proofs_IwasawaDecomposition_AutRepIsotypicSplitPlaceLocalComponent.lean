-- Prove2me | Definitions.hex_fe.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutRepIsotypicSplitPlaceLocalComponent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutRepIsotypicSplitPlaceLocalComponent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:39:34.573453+00:00
-- url     : https://prove2.me/theorems/feecfcdd-5007-5014-bb08-18c8f4b491a1
-- title:
--   Aut Rep Isotypic Split Place Local Component
-- statement:
--   Definitions and structural lemmas for Aut Rep Isotypic Split Place Local Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutRepIsotypicSplitPlaceLocalComponent.lean

import Mathlib
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSplit
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.HeckeFrob
end GlobalTheory.HeckeFrob


