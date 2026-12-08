-- Prove2me | Definitions.hex_e3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdemMemIdAt
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdemMemIdAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T00:17:20.609493+00:00
-- url     : https://prove2.me/theorems/e37237eb-d57c-5a61-8ed1-c7d539a1a18c
-- title:
--   Place Idem Mem Id At
-- statement:
--   Definitions and structural lemmas for Place Idem Mem Id At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceIdemMemIdAt.lean

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceIdemFacts
variable {D : D7}
end GlobalTheory.PlaceIdemFacts
end


