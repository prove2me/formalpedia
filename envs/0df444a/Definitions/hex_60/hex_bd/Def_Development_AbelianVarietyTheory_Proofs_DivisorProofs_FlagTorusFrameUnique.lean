-- Prove2me | Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:04:56.274108+00:00
-- url     : https://prove2.me/theorems/60bd5805-ab70-58c6-aa46-0afb3b3c4ab3
-- title:
--   Flag Torus Frame Unique
-- statement:
--   Definitions and structural lemmas for Flag Torus Frame Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameUnique.lean

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingDominatesPointStatement
import Definitions.hex_29.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmoothStatement
import Definitions.hex_77.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusEigenFrameCompatStatement
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointExtendsCharacterStatement
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSectionStatement
import Definitions.hex_ba.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameTransitionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


