-- Prove2me | Definitions.hex_5c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointsUniformisationsWeilPairingGalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointsUniformisationsWeilPairingGalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:57:40.277483+00:00
-- url     : https://prove2.me/theorems/5c7d9d27-47d6-5f02-a705-ddf2f7d99325
-- title:
--   Exists Generic Points Uniformisations Weil Pairing Gal Statement
-- statement:
--   Definitions and structural lemmas for Exists Generic Points Uniformisations Weil Pairing Gal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPointsUniformisationsWeilPairingGalStatement.lean

import Mathlib
import Definitions.hex_ca.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointsUniformisationsWeilPairingGal
import Mathlib
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharactersRestrictLinearToTraitUniformisation
import Definitions.hex_f1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaMovesTameRootStatement
import Definitions.hex_1f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationTorusMonoAndFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open MonObj
open Classical


