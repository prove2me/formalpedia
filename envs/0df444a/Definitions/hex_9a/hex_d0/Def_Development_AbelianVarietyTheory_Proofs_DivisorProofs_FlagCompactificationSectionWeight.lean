-- Prove2me | Definitions.hex_9a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSectionWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSectionWeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:23.454592+00:00
-- url     : https://prove2.me/theorems/9ad085e8-4173-54b4-9f30-3d5d0981756f
-- title:
--   Flag Compactification Section Weight
-- statement:
--   Definitions and structural lemmas for Flag Compactification Section Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCompactificationSectionWeight.lean

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open CategoryTheory.Limits
noncomputable section
namespace GlobalTheory.ShFam.CoordField
end GlobalTheory.ShFam.CoordField


