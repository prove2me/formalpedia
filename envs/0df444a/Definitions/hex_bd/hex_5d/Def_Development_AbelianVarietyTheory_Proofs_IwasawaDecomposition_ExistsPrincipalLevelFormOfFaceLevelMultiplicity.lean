-- Prove2me | Definitions.hex_bd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrincipalLevelFormOfFaceLevelMultiplicity
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrincipalLevelFormOfFaceLevelMultiplicity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:21.685348+00:00
-- url     : https://prove2.me/theorems/bd5d5609-8b02-5161-992a-4a3d3fb94ea2
-- title:
--   Exists Principal Level Form Of Face Level Multiplicity
-- statement:
--   Definitions and structural lemmas for Exists Principal Level Form Of Face Level Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrincipalLevelFormOfFaceLevelMultiplicity.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLevelGroupFaceLevelIffFlagGroupStatement
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.MultLevelP
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
end GlobalTheory.MultLevelP
end


