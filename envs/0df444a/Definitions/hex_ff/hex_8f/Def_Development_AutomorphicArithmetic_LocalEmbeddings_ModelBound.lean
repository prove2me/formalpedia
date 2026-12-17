-- Prove2me | Definitions.hex_ff.hex_8f.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ModelBound
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ModelBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:02:11.641137+00:00
-- url     : https://prove2.me/theorems/ff8f64d8-733f-536c-bd0a-016f850eb0cc
-- title:
--   Model Bound
-- statement:
--   Definitions and structural lemmas for Model Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ModelBound.lean

import Mathlib
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_99.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverLocallyOfFiniteTypeStatement
import Definitions.hex_7a.hex_b2.Def_Development_AutomorphicArithmetic_DivisorFrames_ComplexPointsDenseOpen
import Definitions.hex_c7.hex_08.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsOpenComplexPointsAlgebra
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
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.CompHt GlobalTheory.ChowHt
namespace GlobalTheory.ImageModel
variable {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω]
end GlobalTheory.ImageModel


