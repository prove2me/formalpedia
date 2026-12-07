-- Prove2me | Definitions.hex_97.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceLevelOfEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceLevelOfEmbedding
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T20:57:35.559754+00:00
-- url     : https://prove2.me/theorems/976c9ad6-8e92-54e9-97a6-6967e0e31a11
-- title:
--   Congruence Level Of Embedding
-- statement:
--   Definitions and structural lemmas for Congruence Level Of Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CongruenceLevelOfEmbedding.lean

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LevRestrict
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end General
open GlobalTheory.UnitaryEmbeddingProperties
variable {D : D7} {A B : HSp D} {c : ℕ} {ε : D.host.E}
end GlobalTheory.LevRestrict


