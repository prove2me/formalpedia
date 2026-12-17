-- Prove2me | Definitions.hex_f1.hex_ac.Def_Development_AutomorphicArithmetic_DivisorFrames_ExtendToInvertibleMatrix
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExtendToInvertibleMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:25:09.75476+00:00
-- url     : https://prove2.me/theorems/f1ac3a27-4bf3-5789-a395-0b0d6c623223
-- title:
--   Extend To Invertible Matrix
-- statement:
--   Definitions and structural lemmas for Extend To Invertible Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExtendToInvertibleMatrix.lean

import Mathlib
import Definitions.hex_0d.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_TriFrDefs
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory


