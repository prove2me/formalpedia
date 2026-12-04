-- Prove2me | Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthPeriodicOfCosetIndicatorExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthPeriodicOfCosetIndicatorExpansion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:05:53.217476+00:00
-- url     : https://prove2.me/theorems/b7068447-9831-53c1-beb3-b5cd4ef09210
-- title:
--   Depth Periodic Of Coset Indicator Expansion
-- statement:
--   Definitions and structural lemmas for Depth Periodic Of Coset Indicator Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthPeriodicOfCosetIndicatorExpansion.lean

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExpansionIff
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.DepthUnf GlobalTheory.SumSize GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DepthUnf
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
end GlobalTheory.DepthUnf
end


