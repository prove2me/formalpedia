-- Prove2me | Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:54:23.349488+00:00
-- url     : https://prove2.me/theorems/040ee52d-1027-52be-9215-d3af595e445e
-- title:
--   Flat Integrable Aa Vac Of Conductor
-- statement:
--   Definitions and structural lemmas for Flat Integrable Aa Vac Of Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatIntegrableAaVacOfConductor.lean

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpowStatement
import Definitions.hex_00.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginDatumValueHalfIntegerPowPlaceAAStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
section Gen
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Gen
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil)
end GlobalTheory.FunObj


