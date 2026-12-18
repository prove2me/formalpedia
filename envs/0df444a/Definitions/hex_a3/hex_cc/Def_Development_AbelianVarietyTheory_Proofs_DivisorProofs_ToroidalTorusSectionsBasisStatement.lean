-- Prove2me | Definitions.hex_a3.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalTorusSectionsBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalTorusSectionsBasisStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:32:18.929393+00:00
-- url     : https://prove2.me/theorems/a3cc57f1-117e-58fa-8642-dd3e6b23badb
-- title:
--   Toroidal Torus Sections Basis Statement
-- statement:
--   Definitions and structural lemmas for Toroidal Torus Sections Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalTorusSectionsBasisStatement.lean

import Mathlib
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalTorusSectionsBasis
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


