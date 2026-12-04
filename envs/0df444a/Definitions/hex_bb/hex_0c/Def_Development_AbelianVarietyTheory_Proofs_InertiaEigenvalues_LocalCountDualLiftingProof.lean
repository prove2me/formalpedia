-- Prove2me | Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDualLiftingProof
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDualLiftingProof
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:55.768912+00:00
-- url     : https://prove2.me/theorems/bb0c3a9e-ba55-5471-adc4-8dc00840e67c
-- title:
--   Local Count Dual Lifting Proof
-- statement:
--   Definitions and structural lemmas for Local Count Dual Lifting Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountDualLiftingProof.lean

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinsetStatement
import Definitions.hex_76.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllSubSumsOfLiftFamilyMatrixFamilyStatement
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesMemSpanPushoutSummandLatticeStatement
import Definitions.hex_78.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestrictionStatement
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePotentialFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
namespace GlobalTheory.Pass.LocDual
end GlobalTheory.Pass.LocDual


