-- Prove2me | Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:55.45281+00:00
-- url     : https://prove2.me/theorems/c7651a66-77e4-564e-987a-44c6be23eb53
-- title:
--   Cover Morphism Generic Point Specializes Statement
-- statement:
--   Definitions and structural lemmas for Cover Morphism Generic Point Specializes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverMorphismGenericPointSpecializesStatement.lean

import Mathlib
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializes
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_37.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowOfFramesTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical


