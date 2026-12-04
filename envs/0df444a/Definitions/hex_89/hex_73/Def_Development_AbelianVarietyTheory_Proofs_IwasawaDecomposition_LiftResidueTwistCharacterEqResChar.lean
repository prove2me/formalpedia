-- Prove2me | Definitions.hex_89.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResChar
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResChar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:12:05.301304+00:00
-- url     : https://prove2.me/theorems/89735453-5a2c-5938-954c-1bee218942c7
-- title:
--   Lift Residue Twist Character Eq Res Char
-- statement:
--   Definitions and structural lemmas for Lift Residue Twist Character Eq Res Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftResidueTwistCharacterEqResChar.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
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
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Mem.LevResXi
end GlobalTheory.Mem.LevResXi


