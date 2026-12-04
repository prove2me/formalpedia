-- Prove2me | Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerRowFormsEqLevelClassSum
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerRowFormsEqLevelClassSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:52:10.541361+00:00
-- url     : https://prove2.me/theorems/a82b4ea9-5e8e-5be3-b8ce-cc21d3268e6b
-- title:
--   Hilbert Inner Row Forms Eq Level Class Sum
-- statement:
--   Definitions and structural lemmas for Hilbert Inner Row Forms Eq Level Class Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HilbertInnerRowFormsEqLevelClassSum.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.Mem.TopGram
end GlobalTheory.Mem.TopGram


