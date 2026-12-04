-- Prove2me | Definitions.hex_f2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelAdelicTypeImpliesLiftLawStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelAdelicTypeImpliesLiftLawStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:45:31.739678+00:00
-- url     : https://prove2.me/theorems/f2f29856-cfff-5ab6-a333-d631a3cb9536
-- title:
--   Base Level Adelic Type Implies Lift Law Statement
-- statement:
--   Definitions and structural lemmas for Base Level Adelic Type Implies Lift Law Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseLevelAdelicTypeImpliesLiftLawStatement.lean

import Mathlib
import Definitions.hex_00.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelAdelicTypeImpliesLiftLaw
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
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


