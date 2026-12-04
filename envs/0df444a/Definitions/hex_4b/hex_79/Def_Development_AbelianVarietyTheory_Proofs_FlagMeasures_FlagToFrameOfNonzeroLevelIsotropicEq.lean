-- Prove2me | Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:45.880225+00:00
-- url     : https://prove2.me/theorems/4b79de8f-8950-503f-9ae2-5737081cc693
-- title:
--   Flag To Frame Of Nonzero Level Isotropic Eq
-- statement:
--   Definitions and structural lemmas for Flag To Frame Of Nonzero Level Isotropic Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagToFrameOfNonzeroLevelIsotropicEq.lean

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypeAsm.StabRat
open Formalism.HermitianLatticeCounting.S6
section Conj
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
end Conj
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm.StabRat
namespace GlobalTheory.TypeAsm
open StabRat GlobalTheory.DegAsm.AdaptInv
end GlobalTheory.TypeAsm


