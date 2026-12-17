-- Prove2me | Definitions.hex_c4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusExtendsNormalLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusExtendsNormalLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:31.182489+00:00
-- url     : https://prove2.me/theorems/c4f0dafb-51a6-5145-990b-eed9c056f01a
-- title:
--   Split Torus Extends Normal Local Statement
-- statement:
--   Definitions and structural lemmas for Split Torus Extends Normal Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusExtendsNormalLocalStatement.lean

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusExtendsNormalLocal
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.HalfGeo
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory


