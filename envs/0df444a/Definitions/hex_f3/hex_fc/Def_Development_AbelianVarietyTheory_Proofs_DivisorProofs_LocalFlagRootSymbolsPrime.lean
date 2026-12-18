-- Prove2me | Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlagRootSymbolsPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlagRootSymbolsPrime
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:33:16.674255+00:00
-- url     : https://prove2.me/theorems/f3fc553c-ba74-5bf9-96d7-bc2ed7b8e3a0
-- title:
--   Local Flag Root Symbols Prime
-- statement:
--   Definitions and structural lemmas for Local Flag Root Symbols Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFlagRootSymbolsPrime.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_c8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFrames
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFramesGiveFlagStatement
import Definitions.hex_8a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymbolLocalFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
namespace GlobalTheory.TrivFlag
end GlobalTheory.TrivFlag


