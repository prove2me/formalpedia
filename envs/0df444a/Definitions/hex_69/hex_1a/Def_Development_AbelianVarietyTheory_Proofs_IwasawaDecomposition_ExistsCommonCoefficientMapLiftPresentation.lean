-- Prove2me | Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonCoefficientMapLiftPresentation
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonCoefficientMapLiftPresentation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:23.574899+00:00
-- url     : https://prove2.me/theorems/691aac7e-b835-53ef-ad7f-d8408f404484
-- title:
--   Exists Common Coefficient Map Lift Presentation
-- statement:
--   Definitions and structural lemmas for Exists Common Coefficient Map Lift Presentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonCoefficientMapLiftPresentation.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_ff.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryGroupsEquivUnitFormGramOneStatement
import Definitions.hex_7d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseWeightEqForcedLiftWeightStatement
import Definitions.hex_5e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAdelicFormLevelTypeEqColumnLevelStatement
import Definitions.hex_04.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransportedClassSetPresentationReadsEquivariantStatement
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TranslatedStdLatticeEqDecoratedLatticeReindexedStatement
import Definitions.hex_57.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormLevelPrimesIsSplitSetStatement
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
noncomputable section
namespace GlobalTheory.Mem.R3.LiftPresStd
end GlobalTheory.Mem.R3.LiftPresStd


