-- Prove2me | Definitions.hex_20.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleFlagValuation
-- name    : Development_AutomorphicArithmetic_DivisorFrames_AdmissibleFlagValuation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:52:28.176423+00:00
-- url     : https://prove2.me/theorems/2077b6c3-ff1b-5807-a451-357b4bf83ef3
-- title:
--   Admissible Flag Valuation
-- statement:
--   Definitions and structural lemmas for Admissible Flag Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissibleFlagValuation.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_cf.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsStalkPointLift
import Definitions.hex_99.hex_d2.Def_Development_AutomorphicArithmetic_DivisorFrames_TransitionLocalFrame
import Definitions.hex_a5.hex_6e.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameModelsCompat
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagStalkFrame
import Definitions.hex_84.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentModelsCompat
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


