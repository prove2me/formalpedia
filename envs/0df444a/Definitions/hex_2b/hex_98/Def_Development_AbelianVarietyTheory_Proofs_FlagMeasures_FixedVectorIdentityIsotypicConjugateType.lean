-- Prove2me | Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorIdentityIsotypicConjugateType
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorIdentityIsotypicConjugateType
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T14:02:47.030681+00:00
-- url     : https://prove2.me/theorems/2b98fb76-1337-5bd1-bd56-f5d3fb558918
-- title:
--   Fixed Vector Identity Isotypic Conjugate Type
-- statement:
--   Definitions and structural lemmas for Fixed Vector Identity Isotypic Conjugate Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedVectorIdentityIsotypicConjugateType.lean

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
namespace GlobalTheory.IsotConjFix
open Formalism.IndefR.principalLevelFrame
section Gen
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
def Indep {J : Type} (R : J → Submodule ℂ A) (t : Finset J) : Prop :=
  ∀ v : J → A, (∀ j ∈ t, v j ∈ R j) → ∑ j ∈ t, v j = 0 → ∀ j ∈ t, v j = 0
end Gen
end GlobalTheory.IsotConjFix


