-- Prove2me | Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeConjOfIdemSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeConjOfIdemSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T00:09:06.373693+00:00
-- url     : https://prove2.me/theorems/603ffd42-7a40-5fb5-abd1-9cb53efc04c1
-- title:
--   Ne Conj Of Idem Sum
-- statement:
--   Definitions and structural lemmas for Ne Conj Of Idem Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NeConjOfIdemSum.lean

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
namespace GlobalTheory.LocMod.LevelPlaces
open IsDedekindDomain NumberField GlobalTheory.IdemSupport
end GlobalTheory.LocMod.LevelPlaces
end


