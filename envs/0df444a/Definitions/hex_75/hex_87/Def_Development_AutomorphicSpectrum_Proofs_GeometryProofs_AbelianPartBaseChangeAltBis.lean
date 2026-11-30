-- Prove2me | Definitions.hex_75.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeAltBis
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeAltBis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:18:01.577029+00:00
-- url     : https://prove2.me/theorems/7587a67c-54bd-504b-9ecb-8f67c426d0c9
-- title:
--   Abelian Part Base Change Alt Bis
-- statement:
--   Definitions and structural lemmas for Abelian Part Base Change Alt Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartBaseChangeAltBis.lean

import Mathlib
import Definitions.hex_2b.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbPartBaseChange
import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar


