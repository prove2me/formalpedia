-- Prove2me | Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:36:08.192136+00:00
-- url     : https://prove2.me/theorems/2c2b3895-f465-5f9a-a1a7-9517854fec6d
-- title:
--   Adjoint Relation Generator Corr Statement
-- statement:
--   Definitions and structural lemmas for Adjoint Relation Generator Corr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjointRelationGeneratorCorrStatement.lean

import Mathlib
import Definitions.hex_d8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorr
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


