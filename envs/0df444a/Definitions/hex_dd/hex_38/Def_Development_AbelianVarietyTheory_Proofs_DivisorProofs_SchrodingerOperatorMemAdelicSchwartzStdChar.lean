-- Prove2me | Definitions.hex_dd.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOperatorMemAdelicSchwartzStdChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOperatorMemAdelicSchwartzStdChar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:04:01.318401+00:00
-- url     : https://prove2.me/theorems/dd38164b-bbdf-5f98-b8f6-979b3d4b9897
-- title:
--   Schrodinger Operator Mem Adelic Schwartz Std Char
-- statement:
--   Definitions and structural lemmas for Schrodinger Operator Mem Adelic Schwartz Std Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerOperatorMemAdelicSchwartzStdChar.lean

import Mathlib
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SchrSchA
end GlobalTheory.SchrSchA


