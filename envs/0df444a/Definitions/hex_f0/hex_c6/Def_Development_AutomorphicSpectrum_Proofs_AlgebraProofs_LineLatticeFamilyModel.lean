-- Prove2me | Definitions.hex_f0.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineLatticeFamilyModel
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineLatticeFamilyModel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:40.943199+00:00
-- url     : https://prove2.me/theorems/f0c6f7cb-9c80-5b32-8c86-01a0b8dd5615
-- title:
--   Line Lattice Family Model
-- statement:
--   Definitions and structural lemmas for Line Lattice Family Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineLatticeFamilyModel.lean

import Mathlib
import Definitions.hex_ad.hex_2d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenLines
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
namespace GlobalTheory.CompanionTheory.Ar.FlattenLines
end GlobalTheory.CompanionTheory.Ar.FlattenLines


