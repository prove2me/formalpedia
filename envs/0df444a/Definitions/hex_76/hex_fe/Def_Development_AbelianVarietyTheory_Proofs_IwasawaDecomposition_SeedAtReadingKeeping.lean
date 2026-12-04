-- Prove2me | Definitions.hex_76.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeedAtReadingKeeping
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeedAtReadingKeeping
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:19:09.087599+00:00
-- url     : https://prove2.me/theorems/76fe869e-0558-5c8b-83cf-5bab07891ea0
-- title:
--   Seed At Reading Keeping
-- statement:
--   Definitions and structural lemmas for Seed At Reading Keeping, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeedAtReadingKeeping.lean

import Mathlib
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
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
namespace GlobalTheory.SeedChoices
end GlobalTheory.SeedChoices


