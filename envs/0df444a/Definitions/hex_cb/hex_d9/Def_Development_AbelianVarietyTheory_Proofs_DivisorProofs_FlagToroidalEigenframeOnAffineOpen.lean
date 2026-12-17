-- Prove2me | Definitions.hex_cb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenframeOnAffineOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:47:59.010484+00:00
-- url     : https://prove2.me/theorems/cbd9f2ce-426a-539c-9d2d-be8df647ccdd
-- title:
--   Flag Toroidal Eigenframe On Affine Open
-- statement:
--   Definitions and structural lemmas for Flag Toroidal Eigenframe On Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagToroidalEigenframeOnAffineOpen.lean

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSectionStatement
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameUniqueStatement
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointExtendsCharacterStatement
import Definitions.hex_77.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusEigenFrameCompatStatement
import Definitions.hex_ba.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameTransitionStatement
import Definitions.hex_55.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


