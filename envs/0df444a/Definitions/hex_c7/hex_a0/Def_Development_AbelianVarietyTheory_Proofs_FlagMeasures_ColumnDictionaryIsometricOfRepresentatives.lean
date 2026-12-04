-- Prove2me | Definitions.hex_c7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIsometricOfRepresentatives
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIsometricOfRepresentatives
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:39:27.925114+00:00
-- url     : https://prove2.me/theorems/c7a0d666-1f20-5fbc-b741-cc39121e2e2c
-- title:
--   Column Dictionary Isometric Of Representatives
-- statement:
--   Definitions and structural lemmas for Column Dictionary Isometric Of Representatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryIsometricOfRepresentatives.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_7a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumInnerClassRepsIndep
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColsSharpDictionary
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.St
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.St
end


