-- Prove2me | Definitions.hex_1d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericallyFiniteFiniteNearCodimOnePoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericallyFiniteFiniteNearCodimOnePoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:04:27.20065+00:00
-- url     : https://prove2.me/theorems/1dfb642b-76fe-5d2d-9687-2443f0363b24
-- title:
--   Generically Finite Finite Near Codim One Point
-- statement:
--   Definitions and structural lemmas for Generically Finite Finite Near Codim One Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericallyFiniteFiniteNearCodimOnePoint.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbientStatement
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointClosureDimLeAndResidueDegreeNeZeroIffStatement
import Definitions.hex_64.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArithStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.PushFinite
end GlobalTheory.PushFinite


