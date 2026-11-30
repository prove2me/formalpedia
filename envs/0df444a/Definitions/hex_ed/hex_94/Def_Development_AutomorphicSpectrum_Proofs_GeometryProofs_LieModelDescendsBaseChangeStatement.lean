-- Prove2me | Definitions.hex_ed.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDescendsBaseChangeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDescendsBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:19.977137+00:00
-- url     : https://prove2.me/theorems/ed9475e3-6f8f-5024-99c1-e8633dc55dbe
-- title:
--   Lie Model Descends Base Change Statement
-- statement:
--   Definitions and structural lemmas for Lie Model Descends Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelDescendsBaseChangeStatement.lean

import Mathlib
import Definitions.hex_03.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDescendsBaseChange
import Definitions.hex_96.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecStalkSpecializesComp
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieStalk


