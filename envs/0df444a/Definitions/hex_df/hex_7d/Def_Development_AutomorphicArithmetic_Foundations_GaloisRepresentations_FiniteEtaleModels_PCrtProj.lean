-- Prove2me | Definitions.hex_df.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_PCrtProj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_PCrtProj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:36:23.452705+00:00
-- url     : https://prove2.me/theorems/df7d5a6c-55af-5699-9910-2389b03dd81d
-- title:
--   PCrt Proj
-- statement:
--   Definitions and structural lemmas for PCrt Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/PCrtProj.lean

import Mathlib
import Definitions.hex_77.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsEtIdealOfPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev GlobalTheory.UPel.HT.ES
open UpperTheory.Gal.FiniteEtaleModels


