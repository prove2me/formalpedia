-- Prove2me | Definitions.hex_0b.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleModelValuationAlt
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AdmissibleModelValuationAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:53:27.152626+00:00
-- url     : https://prove2.me/theorems/0bc1b4f0-84f5-5206-9e7f-977dc485589c
-- title:
--   Admissible Model Valuation Alt
-- statement:
--   Definitions and structural lemmas for Admissible Model Valuation Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissibleModelValuationAlt.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_bb.hex_32.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleModelValuation
import Definitions.hex_b8.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSphericallyCompleteIsometric
import Definitions.hex_84.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentModelsCompat
import Definitions.hex_8c.hex_37.Def_Development_AutomorphicArithmetic_DivisorFrames_LnStepIsometricBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical


