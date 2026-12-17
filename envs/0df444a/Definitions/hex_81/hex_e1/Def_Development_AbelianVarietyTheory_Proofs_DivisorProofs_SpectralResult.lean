-- Prove2me | Definitions.hex_81.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpectralResult
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpectralResult
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:53:53.544127+00:00
-- url     : https://prove2.me/theorems/81e136bb-a65c-5eed-97db-afcf8cce3310
-- title:
--   Spectral Result
-- statement:
--   Definitions and structural lemmas for Spectral Result, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpectralResult.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open MonObj
open GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HalfGeo.SpecProof
end GlobalTheory.HalfGeo.SpecProof


