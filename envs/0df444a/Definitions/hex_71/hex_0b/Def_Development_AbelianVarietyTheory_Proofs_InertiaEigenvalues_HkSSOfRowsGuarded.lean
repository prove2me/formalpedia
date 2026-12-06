-- Prove2me | Definitions.hex_71.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfRowsGuarded
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfRowsGuarded
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:54.372087+00:00
-- url     : https://prove2.me/theorems/710ba4ef-e6dc-56b4-8983-e9b80e1c0425
-- title:
--   Hk SSOf Rows Guarded
-- statement:
--   Definitions and structural lemmas for Hk SSOf Rows Guarded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HkSSOfRowsGuarded.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeparableCompSmul
import Definitions.hex_5a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupEigenspaceEqTopOfAeval
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCharpolyLatticeKillsSpanStatement
import Definitions.hex_59.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open Formalism.IndefR.NX
open scoped TensorProduct
namespace GlobalTheory.GoodSpan
end GlobalTheory.GoodSpan


