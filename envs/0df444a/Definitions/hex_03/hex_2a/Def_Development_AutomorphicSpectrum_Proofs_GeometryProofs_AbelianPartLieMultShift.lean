-- Prove2me | Definitions.hex_03.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLieMultShift
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLieMultShift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:10:02.835824+00:00
-- url     : https://prove2.me/theorems/032a5b57-4b06-58a1-aa26-28f62ce19c48
-- title:
--   Abelian Part Lie Mult Shift
-- statement:
--   Definitions and structural lemmas for Abelian Part Lie Mult Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianPartLieMultShift.lean

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_b8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionTangentExactStatement
import Definitions.hex_4a.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionModuleStructureStatement
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceBasisExistsStatement
import Definitions.hex_18.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenDecompositionExactSequenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.AbMult
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar.AbMult


