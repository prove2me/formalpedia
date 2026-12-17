-- Prove2me | Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:42:43.596844+00:00
-- url     : https://prove2.me/theorems/b46c48d4-443b-5549-89fa-772be112a971
-- title:
--   Local System Model Exists Statement
-- statement:
--   Definitions and structural lemmas for Local System Model Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelExistsStatement.lean

import Mathlib
import Definitions.hex_c2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExists
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)


