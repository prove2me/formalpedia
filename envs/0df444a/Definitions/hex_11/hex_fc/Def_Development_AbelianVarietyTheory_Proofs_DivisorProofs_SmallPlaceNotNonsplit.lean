-- Prove2me | Definitions.hex_11.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceNotNonsplit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceNotNonsplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:49:42.734113+00:00
-- url     : https://prove2.me/theorems/11fcdc83-746f-54ad-8016-acecb3785ade
-- title:
--   Small Place Not Nonsplit
-- statement:
--   Definitions and structural lemmas for Small Place Not Nonsplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallPlaceNotNonsplit.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitAtSmallPlaces
end GlobalTheory.SplitAtSmallPlaces


